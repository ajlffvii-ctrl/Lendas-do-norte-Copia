#!/usr/bin/env python3
"""Troca as maos do modelo por maos novas, construidas de proposito.

A malha original (Universal Base Characters, simplificada) tem dedos de
secao em losango com 4 vertices por falange, raio grande demais para o
espacamento entre os dedos e ponta em cone: de perto le como garra de
tres pontas, e encurtar/engrossar (tools/fix_dedos_modelo.py) nao resolve
a topologia. Este script enxerta uma mao nova em cada malha que traz
maos (corpo do heroi perto/longe, as 12 roupas de tecido e o morto-vivo):

  - palma de secao supereliptica (8 pontos, 5 estacoes do pulso aos
    nos dos dedos), com o monte do polegar;
  - dedos como capsulas de 6 lados e 4 aneis (base dentro da palma,
    juntas, pre-ponta), raio natural afinando, ponta arredondada,
    espacamento com folga entre vizinhos, leve abertura em leque;
  - pesos nos mesmos ossos (mao e falanges), entao animacoes, pegadas
    de arma/escudo/arco e ancoras continuam valendo;
  - cor/textura de cada vertice e material de cada triangulo copiados
    do vizinho mais proximo da mao antiga (pele, luva da armadura de
    aco e pele do morto-vivo saem certos sem caso especial).

Os triangulos antigos da mao saem das listas (perto e longe; longe usa
um subconjunto dos triangulos novos) e os vertices que so eles usavam
sao reaproveitados, para nenhuma malha passar de 4096 vertices.
Rodar de novo nao enxerta duas vezes (marcador por arquivo).

Uso: python3 tools/build_maos.py [--dry-run]
"""
import re
import sys

import numpy as np

MARCADOR = "/* maos novas enxertadas por tools/build_maos.py */"

# arquivo -> [(base do array, sexo, nome da malha SkinMesh ou None p/ [4])]
ALVOS = {
    "src/skin_data.c": [("hero_m_c0_l0", "m", "hero_m_p0_l0"),
                        ("hero_m_c0_l1", "m", "hero_m_p0_l1")],
    "src/skin_data_b.c": [("hero_f_c0_l0", "f", "hero_f_p0_l0")],
    "src/skin_data_c.c": [("hero_f_c0_l1", "f", "hero_f_p0_l1")],
    "src/outfit_data.c": [("of_m_" + n, "m", None) for n in
                          ("hunter", "linen", "wool", "couro", "malha", "aco")],
    "src/outfit_data_f.c": [("of_f_" + n, "f", None) for n in
                            ("hunter", "linen", "wool", "couro", "malha", "aco")],
    "src/outfit_data_z.c": [("of_m_zumbi", "m", None)],
}

# material da mao em cada malha (flag, regiao): pele, luva de couro da
# armadura de aco, pele texturizada do morto-vivo
MATERIAIS_MAO = {(8, 0), (0, 4), (64, 1)}


def norm(v):
    return v / np.linalg.norm(v)


def juntas(sexo):
    txt = open("src/clip_data.c").read()
    m = re.search(r"skin_jpos_%s\[\d+\] = \{(.*?)\};" % sexo, txt, re.S)
    return np.array([float(x) for x in re.findall(r"-?[\d.]+", m.group(1))]).reshape(-1, 3)


# ---------------------------------------------------------------- mao nova
def constroi_mao(J, lado, sexo):
    """lado +1 = esquerda (x+), -1 = direita. Devolve dict com vertices
    (pos, nrm, wb, ww) e triangulos de perto/longe (indices locais)."""
    mao = 10 if lado > 0 else 34
    ante = mao - 1
    # indicador, medio, anelar, minimo, polegar (ordem do lado do polegar)
    bases = [mao + 1, mao + 5, mao + 13, mao + 9, mao + 17]
    esc = 1.0 if sexo == "m" else 0.92
    W = J[mao].copy()
    nos = np.array([J[b] for b in bases[:4]])
    eixo = norm(nos.mean(0) - W)
    largura = norm(np.array([0.0, 0.0, 1.0]) - eixo * eixo[2])
    grossura = norm(np.cross(largura, eixo))
    if grossura[1] < 0:
        grossura = -grossura
    comp_palma = float(np.linalg.norm(nos.mean(0) - W))

    pos, nrm, wb, ww, tom = [], [], [], [], []
    perto, longe = [], []

    def vert(p, n, b0, b1, w, t=1.0):
        pos.append(p)
        nrm.append(norm(n))
        wb.append((b0, b1))
        ww.append(w)
        tom.append(t)
        return len(pos) - 1

    def tri(lista, a, b, c):
        # orienta para fora: normal da face com o mesmo sentido das normais
        fn = np.cross(pos[b] - pos[a], pos[c] - pos[a])
        if fn @ (nrm[a] + nrm[b] + nrm[c]) < 0:
            b, c = c, b
        lista.append((a, b, c))

    def banda(lista, r0, r1):
        n = len(r0)
        for k in range(n):
            k2 = (k + 1) % n
            tri(lista, r0[k], r1[k], r1[k2])
            tri(lista, r0[k], r1[k2], r0[k2])

    # palma: (t do pulso, meia-largura, meia-grossura, osso0, osso1, peso0)
    # Secao arredondada (expoente maior = menos caixa), dorso convexo,
    # palma levemente concava, lado do polegar mais cheio (monte tenar)
    # e ultima estacao com o relevo dos nos dos dedos. Mesmo numero de
    # vertices da versao anterior: a roupa de couro ja esta em 4084/4096.
    NP = 8
    estacoes = [
        (-0.062, 0.027, 0.0190, ante, mao, 120),
        (-0.010, 0.034, 0.0185, mao, ante, 215),
        (0.048, 0.041, 0.0165, mao, mao, 255),
        (comp_palma + 0.002, 0.038, 0.0115, mao, mao, 255),
    ]
    expo = (0.92, 0.82, 0.78, 0.88)
    arco = (-0.001, 0.000, 0.0015, -0.001)   # dorso arqueado, ponta em concha
    nos_u = [float((n - (W + eixo * comp_palma)) @ largura) for n in nos]
    aneis = []
    for si, (t, ml, mg, b0, b1, w) in enumerate(estacoes):
        centro = W + eixo * t + grossura * arco[si] + largura * (0.002 if si in (1, 2) else 0.0)
        anel = []
        for k in range(NP):
            a = 2 * np.pi * k / NP
            ca, sa = np.cos(a), np.sin(a)
            e = expo[si]
            u = np.sign(ca) * abs(ca) ** e * ml * esc
            v = np.sign(sa) * abs(sa) ** e * mg * esc
            u *= (1.0, 1.10, 1.13, 1.05)[si] if ca > 0 else (1.0, 0.96, 0.97, 1.0)[si]
            if sa > 0:
                v *= 1.18                    # dorso convexo
            else:
                v *= 0.80                    # palma mais fina
                v += (0.0, 0.5, 1.0, 0.6)[si] * (-sa) * (1 - ca * ca) * 0.0035  # concava
            p = centro + largura * u + grossura * v
            if si == 3:  # fileira dos nos arqueada: o meio avanca mais
                p = p + eixo * (0.007 * max(0.0, 1.0 - (u / (ml * esc)) ** 2))
            # monte do polegar: lado do polegar (+largura) e lado da palma
            # (-grossura), no meio da palma; monte menor do lado do minimo
            monte = max(0.0, ca) * max(0.0, -sa) * (0.0, 0.8, 1.0, 0.25)[si]
            p = p + largura * (monte * 0.006) - grossura * (monte * 0.0045)
            monte2 = max(0.0, -ca) * max(0.0, -sa) * (0.0, 0.4, 0.7, 0.2)[si]
            p = p - largura * (monte2 * 0.002) - grossura * (monte2 * 0.002)
            if si == 3 and sa > 0:           # relevo dos nos dos dedos
                bump = max(np.exp(-((u - nu) / 0.012) ** 2) for nu in nos_u)
                p = p + grossura * (0.0022 * bump * sa)
            n = largura * (u / (ml * ml)) + grossura * (v / (mg * mg))
            if sa > 0.3:
                tom_v = 1.04
            elif sa < -0.3:  # centro da palma em sombra, montes mais claros
                tom_v = 0.84 + 0.16 * abs(ca) + (0.05 if ca > 0.3 else 0.0)
            else:
                tom_v = 1.0
            anel.append(vert(p, n, b0, b1, w, tom_v))
        aneis.append(anel)
    for r0, r1 in zip(aneis, aneis[1:]):
        banda(perto, r0, r1)
    banda(longe, aneis[0], aneis[2])
    banda(longe, aneis[2], aneis[3])
    tampa = vert(W + eixo * (comp_palma - 0.002) - grossura * 0.004, eixo, mao, mao, 255, 0.97)
    for k in range(NP):
        tri(perto, aneis[-1][k], tampa, aneis[-1][(k + 1) % NP])
        tri(longe, aneis[-1][k], tampa, aneis[-1][(k + 1) % NP])

    # dedos: (comprimento, raio, abertura em leque em graus)
    dedos = [(0.062, 0.0094, 5.0), (0.070, 0.0096, 1.0), (0.064, 0.0091, -3.0),
             (0.050, 0.0079, -7.0), (0.058, 0.0110, 0.0)]
    NS = 6
    for (b, (comp, raio, leque)) in zip(bases, dedos):
        A, B = J[b].copy(), J[b + 3].copy()
        d = norm(B - A)
        if b == bases[4]:                    # polegar: nasce no monte tenar,
            A = A + largura * 0.002 - grossura * 0.002   # mais ereto e
            d = norm(d * 0.96 + eixo * 0.08 + largura * 0.03)  # volumoso
        if leque:
            ang = np.radians(leque)
            d = norm(d * np.cos(ang) + largura * np.sin(ang))
        w2 = norm(largura - d * (largura @ d))
        t2 = norm(np.cross(w2, d))
        if t2[1] < 0:
            t2, w2 = -t2, -w2
        comp *= esc
        raio *= esc
        # (fracao do comprimento, fator do raio, osso0, osso1, peso0)
        f0 = -0.30 if b == bases[4] else -0.14
        aneis_d = []
        for f, rf, b0, b1, w in [(f0, 1.10, b, mao, 140),
                                 (0.40, 1.02, b, b + 1, 128),
                                 (0.70, 0.94, b + 1, b + 2, 128),
                                 (0.93, 0.58, b + 2, b + 2, 255)]:
            c = A + d * (comp * f)
            anel = []
            for k in range(NS):
                a = 2 * np.pi * k / NS + np.pi / NS
                radial = w2 * np.cos(a) + t2 * np.sin(a)
                # secao oval: mais larga que grossa, dorso levemente achatado
                achata = 0.92 if np.sin(a) > 0 else 1.0
                p = c + w2 * (np.cos(a) * raio * rf * 1.06) + t2 * (np.sin(a) * raio * rf * 0.88 * achata)
                # normal da pre-ponta inclinada para a frente: a ponta
                # sombreia redonda em vez de cone facetado
                nrm_v = radial if f < 0.8 else norm(radial * 0.55 + d * 0.85)
                # unha em placa: so o centro do dorso da falange da ponta;
                # laterais do dedo em sombra suave (contato com o vizinho)
                if f > 0.8 and np.sin(a) > 0.55 and abs(np.cos(a)) < 0.62:
                    tom_v = 1.24
                elif abs(np.cos(a)) > 0.85:
                    tom_v = 0.90
                elif np.sin(a) > 0.3:
                    tom_v = 1.04
                else:
                    tom_v = 0.95
                anel.append(vert(p, nrm_v, b0, b1, w, tom_v))
            aneis_d.append(anel)
        for r0, r1 in zip(aneis_d, aneis_d[1:]):
            banda(perto, r0, r1)
        banda(longe, aneis_d[0], aneis_d[2])
        ponta = vert(A + d * comp, d, b + 2, b + 2, 255)
        for k in range(NS):
            tri(perto, aneis_d[-1][k], ponta, aneis_d[-1][(k + 1) % NS])
            tri(longe, aneis_d[2][k], ponta, aneis_d[2][(k + 1) % NS])

    return {"pos": np.array(pos), "nrm": np.array(nrm), "wb": wb, "ww": ww, "tom": tom,
            "perto": perto, "longe": longe}


# ------------------------------------------------------------- arrays em C
def acha(txt, nome):
    m = re.search(r"(?:static )?const [^=]*? %s\[(\d+)\] = \{(.*?)\};" % re.escape(nome),
                  txt, re.S)
    return m


def numeros(txt, nome):
    m = acha(txt, nome)
    if not m:
        return None
    return np.array([float(x.rstrip("f")) for x in
                     re.findall(r"-?\d+(?:\.\d+)?(?:e[-+]?\d+)?f?", m.group(2))])


def escreve(txt, nome, valores, fmt):
    """Substitui o array inteiro (tamanho e conteudo), 12 numeros por linha."""
    m = acha(txt, nome)
    if not m:
        sys.exit("array nao encontrado: " + nome)
    cabeca = txt[m.start():m.start(1)]
    linhas = []
    for i in range(0, len(valores), 12):
        linhas.append("    " + ", ".join(fmt(v) for v in valores[i:i + 12]) + ",")
    novo = "%s%d] = {\n%s\n};" % (cabeca, len(valores), "\n".join(linhas))
    return txt[:m.start()] + novo + txt[m.end():]


def fnum(v):
    return "%.5ff" % v


def inum(v):
    return str(int(round(v)))


# ---------------------------------------------------------------- enxerto
def enxerta(txt, base, sexo, J):
    pos = numeros(txt, base + "_pos").reshape(-1, 3)
    nrm = numeros(txt, base + "_nrm").reshape(-1, 3)
    wb = numeros(txt, base + "_wb").reshape(-1, 2).astype(int)
    ww = numeros(txt, base + "_ww")
    vcol = numeros(txt, base + "_vcol")
    uv = numeros(txt, base + "_uv")
    if vcol is not None:
        vcol = vcol.reshape(-1, 3)
    if uv is not None:
        uv = uv.reshape(-1, 2)
    pulso = 0.706 if sexo == "m" else 0.641

    regiao = np.zeros(len(pos), bool)     # vertices da mao (com manga)
    for lado, ossos in [(1, range(10, 31)), (-1, range(34, 55))]:
        regiao |= (np.array([any(b in ossos for b in linha) for linha in wb])
                   & (pos[:, 0] * lado > pulso - 0.055)
                   & (pos[:, 1] > 1.28) & (pos[:, 1] < 1.56))

    listas = []                            # (sufixo, tris, flg, reg, col, mod)
    for suf in ("", "0", "1", "2"):
        tris = numeros(txt, base + "_tri" + suf)
        if tris is None:
            continue
        listas.append([suf, tris.reshape(-1, 3).astype(int),
                       numeros(txt, base + "_flg" + suf),
                       numeros(txt, base + "_reg" + suf),
                       numeros(txt, base + "_col" + suf),
                       numeros(txt, base + "_mod" + suf)])
        if listas[-1][4] is not None:
            listas[-1][4] = listas[-1][4].reshape(-1, 3)

    def removido(t, f, r):
        if not regiao[t].all():
            return False
        # mao e ponta de manga/bracelete: o tubo do pulso novo cobre a
        # transicao, e liberar esses vertices mantem a malha <= 4096
        return abs(pos[t][:, 0].mean()) > pulso - 0.030

    # vertices reaproveitaveis: so aparecem em triangulos removidos
    usados_fora = set()
    removidos = []                         # (centroide, lado, flg, reg, col, mod)
    for suf, tris, flg, reg, col, mod in listas:
        for i, t in enumerate(tris):
            r = reg[i] if reg is not None else 0
            if removido(t, flg[i], r):
                removidos.append((pos[t].mean(0), 1 if pos[t][:, 0].mean() > 0 else -1,
                                  flg[i], r,
                                  col[i] if col is not None else None,
                                  mod[i] if mod is not None else None))
            else:
                usados_fora.update(t.tolist())
    livres = [i for i in range(len(pos)) if regiao[i] and i not in usados_fora]

    # mao nova dos dois lados, com cor/textura do vizinho antigo mais perto
    maos = {lado: constroi_mao(J, lado, sexo) for lado in (1, -1)}
    novos = []
    for lado in (1, -1):
        m = maos[lado]
        antigos = np.where(regiao & (pos[:, 0] * lado > 0))[0]
        for p in m["pos"]:
            perto_i = antigos[np.argmin(((pos[antigos] - p) ** 2).sum(1))]
            novos.append((lado, perto_i, antigos))
    total_novos = sum(len(maos[l]["pos"]) for l in (1, -1))
    vagas = livres + list(range(len(pos), len(pos) + max(0, total_novos - len(livres))))
    nverts = max(len(pos), (vagas[-1] + 1) if vagas else len(pos))
    if nverts > 4096:
        sys.exit("%s: %d vertices, passa de 4096" % (base, nverts))

    pos2 = np.zeros((nverts, 3)); pos2[:len(pos)] = pos
    nrm2 = np.zeros((nverts, 3)); nrm2[:len(pos)] = nrm
    wb2 = np.zeros((nverts, 2), int); wb2[:len(pos)] = wb
    ww2 = np.zeros(nverts); ww2[:len(pos)] = ww
    vcol2 = uv2 = None
    if vcol is not None:
        vcol2 = np.zeros((nverts, 3)); vcol2[:len(pos)] = vcol
    if uv is not None:
        uv2 = np.zeros((nverts, 2)); uv2[:len(pos)] = uv

    indice = {}                            # (lado, vertice local) -> vaga
    vi = 0
    for lado in (1, -1):
        m = maos[lado]
        for j in range(len(m["pos"])):
            vaga = vagas[vi]
            _, vizinho, antigos = novos[vi]
            vi += 1
            indice[(lado, j)] = vaga
            pos2[vaga] = m["pos"][j]
            nrm2[vaga] = np.clip(np.round(m["nrm"][j] * 127), -127, 127)
            wb2[vaga] = m["wb"][j]
            ww2[vaga] = m["ww"][j]
            if vcol2 is not None:
                vcol2[vaga] = np.clip(np.median(vcol[antigos], axis=0) * m["tom"][j], 0, 255)
            if uv2 is not None:
                uv2[vaga] = uv[vizinho]

    def triangulos_novos(longe):
        saida = []
        for lado in (1, -1):
            m = maos[lado]
            for t in m["longe" if longe else "perto"]:
                gt = tuple(indice[(lado, j)] for j in t)
                centro = pos2[list(gt)].mean(0)
                cand = [r for r in removidos if r[1] == lado]
                r = min(cand, key=lambda r: ((r[0] - centro) ** 2).sum())
                saida.append((gt, r[2], r[3], r[4], r[5]))
        return saida

    perto_novos = triangulos_novos(False)
    longe_novos = triangulos_novos(True)

    txt = escreve(txt, base + "_pos", pos2.ravel(), fnum)
    txt = escreve(txt, base + "_nrm", nrm2.ravel(), inum)
    txt = escreve(txt, base + "_wb", wb2.ravel(), inum)
    txt = escreve(txt, base + "_ww", ww2, inum)
    if vcol2 is not None:
        txt = escreve(txt, base + "_vcol", vcol2.ravel(), inum)
    if uv2 is not None:
        txt = escreve(txt, base + "_uv", uv2.ravel(), inum)

    contagens = {}                         # sufixo -> (total, mantidos no prefixo hero)
    for suf, tris, flg, reg, col, mod in listas:
        longe = suf == "2" or (suf == "" and base.endswith("_l1"))
        novos_t = longe_novos if longe else perto_novos
        mantidos = []
        for i, t in enumerate(tris):
            r = reg[i] if reg is not None else 0
            if not removido(t, flg[i], r):
                mantidos.append((i, tuple(t), flg[i], r,
                                 col[i] if col is not None else None,
                                 mod[i] if mod is not None else None))
        # a lista tri0 comeca pelos triangulos do heroi e termina com os do
        # capuz: a mao nova entra logo apos o prefixo do heroi, para a
        # entrada dele (que le so o comeco da lista) enxergar as maos
        prefixo = len(tris)
        if suf == "0":
            bloco = re.search(r"const SkinMesh %s\[4\] = \{(.*?)\n\};" % base, txt, re.S)
            if bloco:
                entradas = re.findall(r"\{ (\d+), (\d+), %s_pos, .* %s_tri0, " % (base, base), bloco.group(1))
                if entradas:
                    prefixo = int(entradas[0][1])
        antes = [(t, f, r, c, md) for i, t, f, r, c, md in mantidos if i < prefixo]
        depois = [(t, f, r, c, md) for i, t, f, r, c, md in mantidos if i >= prefixo]
        todos = antes + novos_t + depois
        contagens[suf] = (len(todos), mantidos, novos_t)
        txt = escreve(txt, base + "_tri" + suf,
                      np.array([t for t, *_ in todos]).ravel(), inum)
        txt = escreve(txt, base + "_flg" + suf, [f for _, f, *_ in todos], inum)
        if reg is not None:
            txt = escreve(txt, base + "_reg" + suf, [r for _, _, r, *_ in todos], inum)
        if col is not None:
            txt = escreve(txt, base + "_col" + suf,
                          np.array([c for _, _, _, c, _ in todos]).ravel(), inum)
        if mod is not None:
            txt = escreve(txt, base + "_mod" + suf, [md for *_, md in todos], inum)
    print("%s: %d vertices (%d reaproveitados), mao nova %d triangulos perto / %d longe"
          % (base, nverts, min(len(livres), total_novos), len(perto_novos), len(longe_novos)))
    return txt, nverts, contagens


def ajusta_entradas(txt, base, nome, nverts, contagens):
    """Atualiza nverts/ntris das entradas SkinMesh desta malha."""
    if nome:                               # heroi: uma entrada so
        padrao = re.compile(r"(const SkinMesh %s = \{ )(\d+)(, )(\d+)(, %s_pos,)"
                            % (nome, base))
        m = padrao.search(txt)
        if not m:
            sys.exit("entrada nao encontrada: " + nome)
        return padrao.sub(lambda m: "%s%d%s%d%s" % (m.group(1), nverts, m.group(3),
                                                    contagens[""][0], m.group(5)), txt, count=1)
    bloco = re.search(r"const SkinMesh %s\[4\] = \{(.*?)\n\};" % base, txt, re.S)
    if not bloco:
        sys.exit("bloco nao encontrado: " + base)
    corpo = bloco.group(1)
    linhas = []
    for linha in corpo.split("\n"):
        m = re.search(r"\{ (\d+), (\d+), %s_pos, .* %s_tri(\d), " % (base, base), linha)
        if not m:
            linhas.append(linha)
            continue
        suf = m.group(3)
        total, mantidos, novos_t = contagens[suf]
        if suf == "0" and int(m.group(2)) < total - len(novos_t) + 1:
            # entrada do heroi: prefixo antigo (sem os removidos) + mao nova;
            # os triangulos do capuz ficam depois, so na entrada do capuz
            # (a lista foi escrita com mantidos na ordem antiga e a mao no
            # fim, entao o prefixo do heroi precisa da mao logo apos ele:
            # tratado em enxerta via contagens; aqui so a contagem)
            ntris = sum(1 for i, *_ in mantidos if i < int(m.group(2))) + len(novos_t)
        else:
            ntris = total
        linha = linha[:m.start(1)] + str(nverts) + linha[m.end(1):]
        m = re.search(r"\{ (\d+), (\d+), %s_pos, .* %s_tri(\d), " % (base, base), linha)
        linha = linha[:m.start(2)] + str(ntris) + linha[m.end(2):]
        linhas.append(linha)
    return txt[:bloco.start(1)] + "\n".join(linhas) + txt[bloco.end(1):]


def main():
    dry = "--dry-run" in sys.argv
    J = {s: juntas(s) for s in "mf"}
    for arquivo, alvos in ALVOS.items():
        txt = open(arquivo).read()
        if MARCADOR in txt:
            print("%s: ja aplicado, pulando" % arquivo)
            continue
        for base, sexo, nome in alvos:
            txt, nverts, contagens = enxerta(txt, base, sexo, J[sexo])
            txt = ajusta_entradas(txt, base, nome, nverts, contagens)
        if not dry:
            open(arquivo, "w").write(MARCADOR + "\n" + txt)


if __name__ == "__main__":
    main()
