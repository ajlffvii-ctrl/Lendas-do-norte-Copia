/* Som: musica em streaming do disco (PCM 22050 Hz estereo, com troca suave entre faixas) e efeitos
   em ADPCM na memoria do SPU2 (audsrv). Se algo falhar (modulo, disco), o jogo segue mudo. */
#ifndef AUDIO_H
#define AUDIO_H

#include "sons.h"

void audio_init(void);
/* efeito: volume 0..100, pan -100 (esquerda) .. 100 (direita) */
void audio_sfx(int id, int vol, int pan);
/* voz de dialogo (SFX_VOZ_*): canal fixo do SPU2, uma fala por vez (a nova corta a anterior) */
void audio_voice(int id);
/* troca a musica (MUS_*, ou MUS_NENHUMA para silencio) com transicao suave; repetir a mesma nao faz nada */
void audio_music(int mus);
/* volumes das opcoes, 0..100: musica (streaming), efeitos (SPU2) e vozes de dialogo (misturadas) */
void audio_volumes(int musica, int efeitos, int vozes);
/* uma vez por quadro: entrega a musica ao audsrv e le um pedaco do disco */
void audio_update(void);
/* linha de estado para a tela de desempenho */
void audio_debug(char *buf, int len);
int  audio_ok(void);

#endif
