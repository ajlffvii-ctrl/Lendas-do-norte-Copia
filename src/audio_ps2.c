/* Som no PS2 com o audsrv (PS2SDK), tudo na linha principal do jogo (sem linhas extras, sem retorno do IOP):
   - efeitos: SOM/SONS.PAK (ADPCM do SPU2) lido do disco no inicio e enviado a memoria do SPU2;
   - musica: SOM/<NOME>.PCM (22050 Hz, 16 bits, estereo), localizados no disco no inicio. A cada quadro,
     audio_update() pergunta ao audsrv quanto cabe no buffer dele (~0,1 s), mistura exatamente isso a partir
     de um buffer grande na memoria (~1 s por faixa) e cuida de UMA leitura do disco em segundo plano
     (sceCdRead sem esperar: so confere no quadro seguinte se acabou), entao o jogo nunca para esperando o disco.
     Na troca de faixa a antiga some tocando o que ja esta na memoria (sem ler mais), entao o disco nunca
     fica alternando entre dois arquivos. */
#include <kernel.h>
#include <sifrpc.h>
#include <loadfile.h>
#include <sbv_patches.h>
#include <audsrv.h>
#include <libcdvd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <malloc.h>
#include "audio.h"

extern unsigned char audsrv_irx[];
extern unsigned int size_audsrv_irx;

#define RATE      22050
#define RING      (96 * 1024)          /* por faixa (~1,1 s) */
#define READ_SEC  16                   /* setores por leitura (32 KB) */
#define READ_STEP (READ_SEC * 2048)
#define MIX_MAX   9216                 /* o buffer do audsrv tem ~9,4 KB */
#define START_AT  (24 * 1024)          /* so comeca a tocar com isto na memoria */
#define FADE_S    0.6f

typedef struct {
    unsigned char *ring;
    int wpos, rpos;                    /* bytes escritos / lidos (crescem sem parar) */
    int mus, reading, ready, fails;
    unsigned int pos;                  /* proximo byte do arquivo a ler (multiplo de 2048) */
    int gen;                           /* muda a cada troca de faixa (descarta leitura antiga) */
    float gain, target;
} Stream;

static int ok, music_ok, music_vol = 70, sfx_vol = 100, voz_vol = 100, want_mus = -1, active, underruns;
static audsrv_adpcm_t sfx[SFX_COUNT];
static int sfx_loaded[SFX_COUNT];
static unsigned int mus_lsn[MUS_COUNT], mus_size[MUS_COUNT];
static int rd_busy, rd_stream, rd_gen, rd_bytes;   /* leitura em andamento */
static int rd_age, revive_t;                       /* quadros esperando o disco / ate reviver faixa morta */
/* ganho por faixa: combate e chefe sao as mais baixas do pacote e sumiam atras
   dos efeitos; sobem aqui sem precisar regravar os arquivos */
static const float mus_gain[MUS_COUNT] = { 1.0f, 1.0f, 1.7f, 1.5f };
static int rd_kind;                                /* 0 = musica, 1 = voz */
/* vozes de dialogo: ficam no SONS.PAK no disco (nao cabem na SPU2); a fala e lida
   sob demanda e misturada ao fluxo PCM da musica, decodificando o ADPCM na EE */
#define VOZ_BUF (160 * 1024)
static unsigned int pak_lsn, pak_size;
static unsigned int voz_off[SFX_COUNT], voz_sz[SFX_COUNT];
static unsigned char voz_buf[VOZ_BUF] __attribute__((aligned(64)));
static const unsigned char *voz_ptr;               /* comeco do blob dentro de voz_buf */
static int voz_want = -1, voz_gen, voz_rd_mod;     /* fala pedida / geracao / resto do setor */
static int voz_tocando, voz_n, voz_dec_pos;        /* proxima amostra a decodificar */
static float voz_fase;                             /* posicao na fala, em amostras de 14700 Hz */
static int voz_s1, voz_s2;
static short voz_ring[8192];                       /* amostras decodificadas a frente da reproducao */
static Stream st[2];
static short mixbuf[MIX_MAX / 2] __attribute__((aligned(64)));
static unsigned char rdbuf[READ_STEP] __attribute__((aligned(64)));
static sceCdRMode rd_mode = { 0, SCECdSpinNom, SCECdSecS2048, 0 };
static const char *mus_names[MUS_COUNT] = MUS_ARQUIVOS;

static int ring_used(const Stream *s) { return s->wpos - s->rpos; }

static void load_sfx(void)
{
    FILE *fp = fopen("cdrom0:\\SOM\\SONS.PAK;1", "rb");
    unsigned int hdr[2 + 2 * SFX_COUNT];
    long size;
    int i, n;
    if (!fp) return;
    fseek(fp, 0, SEEK_END);
    size = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (fread(hdr, 1, sizeof hdr, fp) < 8 || memcmp(hdr, "SNDP", 4) != 0) { fclose(fp); return; }
    n = (int)hdr[1];
    if (n > SFX_COUNT) n = SFX_COUNT;
    for (i = 0; i < n; i++) {
        voz_off[i] = hdr[2 + i * 2];
        voz_sz[i] = hdr[3 + i * 2];
        if (voz_off[i] + voz_sz[i] > (unsigned)size) { voz_sz[i] = 0; continue; }
        if (i >= SFX_VOZ_TORV_01) continue;   /* voz: fica no disco, toca por streaming */
        {
            unsigned char *buf = memalign(64, voz_sz[i] + 64);
            if (!buf) continue;
            fseek(fp, (long)voz_off[i], SEEK_SET);
            if (fread(buf, 1, voz_sz[i], fp) == voz_sz[i]) {
                FlushCache(0);
                sfx_loaded[i] = audsrv_load_adpcm(&sfx[i], buf, (int)voz_sz[i]) == 0;
            }
            free(buf);
        }
    }
    fclose(fp);
}

void audio_init(void)
{
    int ret = 0, i;
    struct audsrv_fmt_t f;

#ifdef LDN_NOSOM
    return;                                               /* versao de teste sem som */
#endif
    sbv_patch_enable_lmb();
    sbv_patch_disable_prefix_check();
    if (SifLoadModule("rom0:LIBSD", 0, NULL) < 0) return;
    if (SifExecModuleBuffer(audsrv_irx, size_audsrv_irx, 0, NULL, &ret) < 0 || ret < 0) return;
    if (audsrv_init() != 0) return;
    audsrv_adpcm_init();
    load_sfx();
    ok = 1;

    f.freq = RATE; f.bits = 16; f.channels = 2;
    if (audsrv_set_format(&f) != 0) return;               /* sem musica; os efeitos funcionam */
    audsrv_set_volume(MAX_VOLUME);
    st[0].ring = memalign(64, RING);
    st[1].ring = memalign(64, RING);
    if (!st[0].ring || !st[1].ring) return;
    sceCdInit(SCECdINoD);
    {
        sceCdlFILE fl;
        if (sceCdSearchFile(&fl, "\\SOM\\SONS.PAK;1")) { pak_lsn = fl.lsn; pak_size = fl.size; }
    }
    for (i = 0; i < MUS_COUNT; i++) {
        char path[48];
        sceCdlFILE fl;
        snprintf(path, sizeof(path), "\\SOM\\%s.PCM;1", mus_names[i]);
        if (sceCdSearchFile(&fl, path)) { mus_lsn[i] = fl.lsn; mus_size[i] = fl.size; }
    }
    st[0].mus = st[1].mus = -1;
    music_ok = 1;
}

int audio_ok(void) { return ok; }

void audio_sfx(int id, int vol, int pan)
{
    int ch;
    if (!ok || id < 0 || id >= SFX_COUNT || !sfx_loaded[id] || vol <= 0) return;
    vol = vol * sfx_vol / 100;                            /* volume dos efeitos das opcoes */
    if (vol > 100) vol = 100;
    if (vol <= 0) return;
    if (pan < -100) pan = -100;
    if (pan > 100) pan = 100;
    ch = audsrv_ch_play_adpcm(-1, &sfx[id]);
    if (ch >= 0) audsrv_adpcm_set_volume_and_pan(ch, vol, pan);
}

/* voz de dialogo: le a fala do SONS.PAK no disco e mistura com a musica;
   a fala nova corta a anterior, sem sobrepor (uma por vez) */
void audio_voice(int id)
{
    if (!ok || !music_ok || id < SFX_VOZ_TORV_01 || id >= SFX_COUNT) return;
    if (!pak_lsn || !voz_sz[id] || voz_sz[id] > VOZ_BUF - 2048) return;
    voz_tocando = 0;
    voz_want = id;
    voz_gen++;
}

/* decodifica os blocos ADPCM em ordem (o estado depende dos anteriores) para o anel */
static void voz_decodifica_ate(int idx)
{
    static const int F[5][2] = {{0,0},{60,0},{115,-52},{98,-55},{122,-60}};
    while (voz_dec_pos <= idx && voz_dec_pos < voz_n + 28) {
        const unsigned char *p = voz_ptr + 16 + (voz_dec_pos / 28) * 16;
        int sh = p[0] & 15, ft = p[0] >> 4, q;
        if (ft > 4) ft = 0;
        for (q = 0; q < 28; q++) {
            int v = (p[2 + q / 2] >> (4 * (q & 1))) & 15;
            int dec;
            if (v > 7) v -= 16;
            dec = (voz_s1 * F[ft][0] + voz_s2 * F[ft][1]) / 64 + v * (1 << (12 - sh));
            if (dec < -32768) dec = -32768;
            if (dec > 32767) dec = 32767;
            voz_s2 = voz_s1; voz_s1 = dec;
            voz_ring[(voz_dec_pos + q) & 8191] = (short)dec;
        }
        voz_dec_pos += 28;
    }
}
static int voz_amostra(int idx)
{
    if (idx < 0) idx = 0;
    if (idx >= voz_n) idx = voz_n - 1;
    voz_decodifica_ate(idx);
    return voz_ring[idx & 8191];
}

void audio_music(int mus) { if (mus >= -1 && mus < MUS_COUNT) want_mus = mus; }

void audio_volumes(int musica, int efeitos, int vozes)
{
    music_vol = musica < 0 ? 0 : musica > 100 ? 100 : musica;
    sfx_vol = efeitos < 0 ? 0 : efeitos > 100 ? 100 : efeitos;
    voz_vol = vozes < 0 ? 0 : vozes > 100 ? 100 : vozes;
}

/* mistura 'bytes' (multiplo de 4) das faixas no mixbuf */
static void mix(int bytes)
{
    int n = bytes / 4, k, i, mv = music_vol * 256 / 100;
    float step = (float)n / (float)RATE / FADE_S;
    memset(mixbuf, 0, bytes);
    for (k = 0; k < 2; k++) {
        Stream *s = &st[k];
        int g0, g1, rp, have, m;
        if (s->mus < 0) continue;
        if (!s->ready) {
            if (ring_used(s) >= START_AT || (!s->reading && ring_used(s) > 0)) s->ready = 1;
            else continue;
        }
        g0 = (int)(s->gain * 256.0f);
        if (s->gain < s->target) { s->gain += step; if (s->gain > s->target) s->gain = s->target; }
        else if (s->gain > s->target) { s->gain -= step; if (s->gain < s->target) s->gain = s->target; }
        g1 = (int)(s->gain * 256.0f);
        have = ring_used(s) & ~3;
        m = have < bytes ? have / 4 : n;
        if (m < n && s->reading) underruns++;
        g0 = (int)(g0 * mv * mus_gain[s->mus]) >> 8;
        g1 = (int)(g1 * mv * mus_gain[s->mus]) >> 8;
        rp = s->rpos % RING;
        for (i = 0; i < m; i++) {
            const short *src = (const short *)(s->ring + rp);
            int g = g0 + (g1 - g0) * i / n;
            int l = mixbuf[i * 2] + (src[0] * g >> 8), r = mixbuf[i * 2 + 1] + (src[1] * g >> 8);
            mixbuf[i * 2] = (short)(l > 32767 ? 32767 : l < -32768 ? -32768 : l);
            mixbuf[i * 2 + 1] = (short)(r > 32767 ? 32767 : r < -32768 ? -32768 : r);
            rp += 4;
            if (rp >= RING) rp = 0;
        }
        s->rpos += m * 4;
        /* faixa que sumiu (ou que acabou a memoria dela depois da troca): para */
        if (k != active && ((s->target <= 0.0f && s->gain <= 0.0f) || (!s->reading && ring_used(s) < 4))) {
            s->mus = -1;
            s->ready = 0;
        }
    }
    /* voz de dialogo por cima da musica (14700 -> 22050 Hz, interpolacao linear) */
    if (voz_tocando) {
        for (i = 0; i < n; i++) {
            int idx = (int)voz_fase;
            float fr = voz_fase - idx;
            int a = voz_amostra(idx), b = voz_amostra(idx + 1);
            int v = (int)((a + (b - a) * fr) * 0.9f * (float)voz_vol / 100.0f);   /* volume das vozes das opcoes */
            int l = mixbuf[i * 2] + v, r = mixbuf[i * 2 + 1] + v;
            mixbuf[i * 2] = (short)(l > 32767 ? 32767 : l < -32768 ? -32768 : l);
            mixbuf[i * 2 + 1] = (short)(r > 32767 ? 32767 : r < -32768 ? -32768 : r);
            voz_fase += 14700.0f / (float)RATE;
            if (voz_fase >= voz_n - 1) { voz_tocando = 0; break; }
        }
    }
}

void audio_update(void)
{
    int avail;
    Stream *s;
    if (!music_ok) return;

    /* troca de faixa: a nova entra no outro lugar; a antiga para de ler e some com o que tem na memoria */
    if (want_mus != st[active].mus) {
        Stream *o = &st[active], *n = &st[active ^ 1];
        /* a antiga so comeca a sumir quando a nova ja tem som na memoria:
           antes ela apagava na hora e a nova ainda estava lendo do disco,
           deixando um buraco de silencio a cada troca */
        if (want_mus < 0) o->target = 0.0f;
        o->reading = 0;
        n->mus = want_mus;
        n->wpos = n->rpos = 0;
        n->gain = 0.0f;
        n->target = 1.0f;
        n->ready = 0;
        n->fails = 0;
        n->pos = 0;
        n->gen++;
        n->reading = want_mus >= 0 && mus_size[want_mus] > 0;
        active ^= 1;
    }

    if (st[active].ready && st[active ^ 1].mus >= 0) st[active ^ 1].target = 0.0f;

    /* entrega ao audsrv exatamente o espaco livre dele */
    avail = audsrv_available();
    if (avail >= 2048) {
        int bytes = avail & ~3;
        if (bytes > MIX_MAX) bytes = MIX_MAX;
        mix(bytes);
        audsrv_play_audio((const char *)mixbuf, bytes);
    }

    /* leitura do disco em segundo plano: confere se a anterior acabou; se nao ha nenhuma, pede a proxima */
    if (rd_busy) {
        if (sceCdSync(1) != 0) {                          /* ainda lendo */
            /* leitura que nunca termina (emulador): sem isto o anel seca e a
               musica some de vez, so os efeitos continuam */
            if (++rd_age > 240) { sceCdStop(); rd_busy = 0; rd_age = 0; }
            else return;
        } else {
        rd_busy = 0;
        rd_age = 0;
        if (rd_kind == 1) {                               /* chegou a fala pedida */
            if (sceCdGetError() == 0 && rd_gen == voz_gen) {
                InvalidDCache(voz_buf, voz_buf + VOZ_BUF - 1);
                voz_ptr = voz_buf + voz_rd_mod;
                if (memcmp(voz_ptr, "APCM", 4) == 0) {
                    memcpy(&voz_n, voz_ptr + 12, 4);
                    voz_fase = 0.0f; voz_dec_pos = 0; voz_s1 = voz_s2 = 0;
                    voz_tocando = voz_n > 28;
                }
            }
        } else {
        s = &st[rd_stream];
        if (sceCdGetError() != 0 || s->gen != rd_gen || !s->reading) {
            if (s->gen == rd_gen && ++s->fails > 8) s->reading = 0;
        } else {
            int got = rd_bytes, w = s->wpos % RING, first;
            InvalidDCache(rdbuf, rdbuf + READ_STEP - 1);
            s->fails = 0;
            first = got < RING - w ? got : RING - w;
            memcpy(s->ring + w, rdbuf, first);
            if (got > first) memcpy(s->ring, rdbuf + first, got - first);
            s->wpos += got;
            s->pos += READ_STEP;
            if (s->pos >= mus_size[s->mus]) s->pos = 0;      /* fim: volta ao comeco (laco) */
        }
        }
        }
    }
    /* a voz tem prioridade no disco; a musica tem ~1 s de reserva no anel */
    if (!rd_busy && voz_want >= 0) {
        unsigned int off = voz_off[voz_want], nsec = (voz_sz[voz_want] + (off & 2047) + 2047) / 2048;
        voz_rd_mod = (int)(off & 2047);
        SyncDCache(voz_buf, voz_buf + VOZ_BUF - 1);
        if (sceCdRead(pak_lsn + off / 2048, nsec, voz_buf, &rd_mode)) {
            rd_busy = 1;
            rd_age = 0;
            rd_kind = 1;
            rd_gen = voz_gen;
            voz_want = -1;
        }
        return;
    }
    s = &st[active];
    /* faixa que desistiu de ler (disco recusando) tenta de novo a cada ~3 s,
       em vez de ficar muda ate a proxima troca de musica */
    if (s->mus >= 0 && !s->reading && mus_size[s->mus] > 0 && ++revive_t > 180) {
        revive_t = 0;
        s->fails = 0;
        s->reading = 1;
    }
    if (s->reading && s->mus >= 0 && RING - ring_used(s) >= READ_STEP) {
        unsigned int left = mus_size[s->mus] - s->pos, nsec;
        rd_bytes = left < READ_STEP ? (int)left & ~3 : READ_STEP;
        nsec = ((unsigned int)rd_bytes + 2047) / 2048;
        SyncDCache(rdbuf, rdbuf + READ_STEP - 1);
        if (rd_bytes > 0 && sceCdRead(mus_lsn[s->mus] + s->pos / 2048, nsec, rdbuf, &rd_mode)) {
            rd_busy = 1;
            rd_age = 0;
            rd_kind = 0;
            rd_stream = active;
            rd_gen = s->gen;
        } else if (++s->fails > 600) s->reading = 0;     /* o disco recusa ha ~10 s: desiste da faixa */
    }
}

void audio_debug(char *buf, int len)
{
    if (!ok) { snprintf(buf, len, "SOM DESLIGADO"); return; }
    snprintf(buf, len, "SOM M%d %dK FALTOU %d", music_ok ? st[active].mus : -9, ring_used(&st[active]) / 1024, underruns);
}
