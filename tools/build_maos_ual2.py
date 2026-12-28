#!/usr/bin/env python3
"""Substitui as maos pelas maos-fonte do manequim da Universal
Animation Library 2 (Quaternius, CC0), a mesma familia dos personagens.

A mao do manequim e segmentada (palma e falanges separadas, com vaos
nas juntas, como um manequim de madeira) e grande demais para o jogo.
Este script:

  - extrai as duas maos da malha principal do GLB (1217 triangulos
    cada, sem as esferas de junta da segunda primitiva);
  - estende cada falange ao longo do osso para fechar os vaos entre
    segmentos e entre dedos e palma, alonga o pulso para cobrir a
    transicao da manga e escala a mao para o esqueleto do jogo
    (homem/mulher), alinhada no osso do pulso;
  - simplifica com QEM preservando os ossos (perto ~340 triangulos,
    longe ~150; aco 320 por limite de vertices da malha);
  - nas roupas de couro, que ja estavam em 4084/4078 de 4096
    vertices, libera ~150 vertices simplificando a roupa (QEM com
    cabeca, maos e pes travados) para a mao nova caber;
  - enxerta reusando a infraestrutura de tools/build_maos.py (cor,
    textura e material do vizinho antigo: pele, luva da armadura de
    aco e pele do morto-vivo saem certos; pegadas e animacoes valem
    porque os pesos ficam nos mesmos ossos).

Uso: python3 tools/build_maos_ual2.py <UAL2_Standard.glb> [--dry-run]
"""
import re
import sys

import numpy as np

import build_maos as bm
import geo
import gltf

MARCADOR = "/* maos do manequim UAL2 enxertadas por tools/build_maos_ual2.py */"

# orcamento de triangulos de perto por mao, por malha
ORCAMENTO = {"of_m_aco": 320, "of_f_aco": 320}
ORCAMENTO_PADRAO = 340
ORCAMENTO_LONGE = 150
# roupas de couro: triangulos de roupa a simplificar para liberar vertices
LIBERA_COURO = {"of_m_couro": 320, "of_f_couro": 320}

_orcamento_atual = ORCAMENTO_PADRAO
_fonte = None          # (pos, juntas, pesos, tris, bind) da malha principal
_cache = {}


def carrega_fonte(caminho):
    global _fonte
    g = gltf.GLTF(caminho)
    pr = g.j["meshes"][0]["primitives"][0]
    V = g.acc(pr["attributes"]["POSITION"])
    J = g.acc(pr["attributes"]["JOINTS_0"]).astype(int)
    W = g.acc(pr["attributes"]["WEIGHTS_0"])
    I = g.acc(pr["indices"]).reshape(-1, 3)
    # solda vertices de mesma posicao (costuras de UV)
    _, first, inv = np.unique(np.round(V, 5), axis=0, return_index=True,
                               return_inverse=True)
    inv = inv.ravel()
    sk = g.j["skins"][0]
    ibm = g.acc(sk["inverseBindMatrices"]).reshape(-1, 4, 4).transpose(0, 2, 1)
    bind = np.array([np.linalg.inv(m)[:3, 3] for m in ibm])
    _fonte = (V[first], J[first], W[first], inv[I], bind)


def extrai(lado):
    V, J, W, I, bind = _fonte
    mao = 10 if lado > 0 else 34
    ossos = list(range(mao, mao + 21))
    w = np.zeros(len(V))
    for k in range(4):
        w += W[:, k] * np.isin(J[:, k], ossos)
    cent = V[I].mean(1)
    sel = ((cent[:, 0] * lado > 0.70) & (w[I].max(1) > 0.01)
           & ((V[I][:, :, 0] * lado) > 0.695).all(1))
    T = I[sel]
    usados = np.unique(T)
    remap = {o: i for i, o in enumerate(usados)}
    return (V[usados].copy(), np.array([[remap[x] for x in t] for t in T]),
            J[usados].copy(), W[usados].copy())


def deforma(P, J, W, lado, sexo, Jg):
    """Fecha os vaos do manequim e escala para o esqueleto do jogo."""
    bind = _fonte[4]
    mao = 10 if lado > 0 else 34
    dom = J[np.arange(len(P)), np.argmax(W, axis=1)]
    P = P.copy()
    # estende cada falange ao longo do osso: os segmentos passam a se
    # sobrepor nas juntas em vez de deixar vao
    for base in (mao + 1, mao + 5, mao + 9, mao + 13, mao + 17):
        for b in range(base, base + 3):
            m = dom == b
            if not m.any():
                continue
            a, bb = bind[b], bind[b + 1]
            eixo = bb - a
            eixo = eixo / np.linalg.norm(eixo)
            meio = (a + bb) / 2
            rel = P[m] - meio
            f = 1.5 if b < base + 2 else 1.32
            if base == mao + 17:            # polegar: menos, para nao afinar
                f = 1.38 if b < base + 2 else 1.28
            P[m] = meio + rel + np.outer((rel @ eixo) * (f - 1), eixo)
    # pulso alongado para cobrir a transicao da manga/bracelete
    m = dom == mao
    rel = P[m] - bind[mao]
    oeste = np.clip(-rel[:, 0] * lado / 0.03, 0, 1)
    rel[:, 0] *= (1 + 0.55 * oeste)
    P[m] = bind[mao] + rel
    # escala para o jogo, alinhada no pulso
    if sexo == "m":
        esc, dz = np.array([0.92, 0.92, 0.82]), 0.010
    else:
        esc, dz = np.array([0.78, 0.80, 0.74]), 0.008
    return Jg[mao] + (P - bind[mao]) * esc + np.array([0, 0, dz * lado])


def simplifica(P, T, J, W, alvo):
    osso = np.zeros((len(P), 65), np.float32)
    for k in range(4):
        np.add.at(osso, (np.arange(len(P)), J[:, k]), W[:, k])
    T2, _, _ = geo.decimate(P, T, T.copy(), alvo, bone=osso,
                            bone_w=2.0, seam_w=8.0)
    usados = np.unique(T2)
    remap = {o: i for i, o in enumerate(usados)}
    return usados, np.array([[remap[x] for x in t] for t in T2])


def mao_ual2(Jg, lado, sexo):
    chave = (lado, sexo, _orcamento_atual)
    if chave in _cache:
        return _cache[chave]
    mao = 10 if lado > 0 else 34
    P, T, J, W = extrai(lado)
    P = deforma(P, J, W, lado, sexo, Jg)
    usados, perto = simplifica(P, T, J, W, _orcamento_atual)
    # longe: simplifica de novo a partir da malha de perto, reusando os
    # mesmos vertices (a lista de longe indexa o mesmo array)
    _, longe_local = simplifica(P[usados], perto, J[usados], W[usados],
                                ORCAMENTO_LONGE)
    pos = P[usados]
    nrm = geo.vnormals(pos, perto)
    wb, ww, tom = [], [], []
    for i in usados:
        # dois ossos mais pesados; osso-folha da ponta vira a falange
        pesos = {}
        for k in range(4):
            b = int(J[i, k])
            if b in (mao + 4, mao + 8, mao + 12, mao + 16, mao + 20):
                b -= 1
            pesos[b] = pesos.get(b, 0.0) + float(W[i, k])
        ordem = sorted(pesos.items(), key=lambda kv: -kv[1])[:2]
        if len(ordem) == 1:
            ordem.append((ordem[0][0], 0.0))
        (b0, w0), (b1, w1) = ordem
        wb.append((b0, b1))
        ww.append(int(round(255 * w0 / max(w0 + w1, 1e-9))))
    for n in nrm:   # dorso mais claro, palma em sombra suave
        tom.append(0.94 + 0.10 * float(np.clip(n[1], -1, 1)))
    saida = {"pos": pos, "nrm": nrm, "wb": wb, "ww": ww, "tom": tom,
             "perto": [tuple(t) for t in perto],
             "longe": [tuple(t) for t in longe_local]}
    _cache[chave] = saida
    return saida


def libera_vertices(txt, base, quantos_tri):
    """Simplifica a roupa (sem cabeca/maos/pes) para liberar vertices."""
    pos = bm.numeros(txt, base + "_pos").reshape(-1, 3)
    nrm = bm.numeros(txt, base + "_nrm").reshape(-1, 3)
    wb = bm.numeros(txt, base + "_wb").reshape(-1, 2).astype(int)
    ww = bm.numeros(txt, base + "_ww")
    vcol = bm.numeros(txt, base + "_vcol").reshape(-1, 3)
    uv = bm.numeros(txt, base + "_uv").reshape(-1, 2)
    tri = bm.numeros(txt, base + "_tri0").reshape(-1, 3).astype(int)
    flg = bm.numeros(txt, base + "_flg0")
    reg = bm.numeros(txt, base + "_reg0")
    bloco = re.search(r"const SkinMesh %s\[4\] = \{(.*?)\n\};" % base, txt, re.S)
    prefixo = int(re.findall(r"\{ (\d+), (\d+), %s_pos," % base,
                             bloco.group(1))[0][1])
    travados = set(range(5, 7)) | set(range(10, 31)) | set(range(34, 55)) \
        | set(range(55, 65))
    lock = np.array([any(b in travados for b in linha) for linha in wb],
                    np.uint8)
    osso = np.zeros((len(pos), 65), np.float32)
    osso[np.arange(len(pos)), wb[:, 0]] += ww / 255.0
    osso[np.arange(len(pos)), wb[:, 1]] += 1 - ww / 255.0
    grp = (flg * 100 + reg).astype(int)
    T2, A2, vivos = geo.decimate(pos, tri, tri.copy(), len(tri) - quantos_tri,
                                 grp=grp, bone=osso, bone_w=1.0,
                                 lock=lock, seam_w=8.0)
    usados = np.unique(T2)
    remap = {o: i for i, o in enumerate(usados)}
    tri2 = np.array([[remap[x] for x in t] for t in T2])
    print("%s: roupa simplificada %d -> %d triangulos, %d -> %d vertices"
          % (base, len(tri), len(tri2), len(pos), len(usados)))
    txt = bm.escreve(txt, base + "_pos", pos[usados].ravel(), bm.fnum)
    txt = bm.escreve(txt, base + "_nrm", nrm[usados].ravel(), bm.inum)
    txt = bm.escreve(txt, base + "_wb", wb[usados].ravel(), bm.inum)
    txt = bm.escreve(txt, base + "_ww", ww[usados], bm.inum)
    txt = bm.escreve(txt, base + "_vcol", vcol[usados].ravel(), bm.inum)
    txt = bm.escreve(txt, base + "_uv", uv[usados].ravel(), bm.inum)
    txt = bm.escreve(txt, base + "_tri0", tri2.ravel(), bm.inum)
    txt = bm.escreve(txt, base + "_flg0", flg[vivos], bm.inum)
    txt = bm.escreve(txt, base + "_reg0", reg[vivos], bm.inum)
    # entradas: nverts novo; prefixo do heroi e total recalculados
    novo_prefixo = int((vivos < prefixo).sum())
    bloco = re.search(r"const SkinMesh %s\[4\] = \{(.*?)\n\};" % base, txt, re.S)
    corpo = bloco.group(1)
    linhas, primeira = [], True
    for linha in corpo.split("\n"):
        m = re.search(r"\{ (\d+), (\d+), %s_pos," % base, linha)
        if m:
            ntris = novo_prefixo if primeira else len(tri2)
            primeira = False
            linha = linha[:m.start(1)] + str(len(usados)) + linha[m.end(1):]
            m = re.search(r"\{ (\d+), (\d+), %s_pos," % base, linha)
            linha = linha[:m.start(2)] + str(ntris) + linha[m.end(2):]
        linhas.append(linha)
    return txt[:bloco.start(1)] + "\n".join(linhas) + txt[bloco.end(1):]


def main():
    global _orcamento_atual
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if not args:
        sys.exit("uso: build_maos_ual2.py <UAL2_Standard.glb> [--dry-run]")
    dry = "--dry-run" in sys.argv
    carrega_fonte(args[0])
    bm.constroi_mao = mao_ual2
    J = {s: bm.juntas(s) for s in "mf"}
    for arquivo, alvos in bm.ALVOS.items():
        txt = open(arquivo).read()
        if MARCADOR in txt:
            print("%s: ja aplicado, pulando" % arquivo)
            continue
        for base, sexo, nome in alvos:
            if base in LIBERA_COURO:
                txt = libera_vertices(txt, base, LIBERA_COURO[base])
            _orcamento_atual = ORCAMENTO.get(base, ORCAMENTO_PADRAO)
            txt, nverts, contagens = bm.enxerta(txt, base, sexo, J[sexo])
            txt = bm.ajusta_entradas(txt, base, nome, nverts, contagens)
        if not dry:
            open(arquivo, "w").write(MARCADOR + "\n" + txt)


if __name__ == "__main__":
    main()
