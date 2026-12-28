#!/usr/bin/env python3
"""Refina mangas e braceletes das roupas ja assadas (outfit_data*).

As mangas vinham amarrotadas da simulacao/decimacao (facetas e vincos
aleatorios no cotovelo e no punho) e os braceletes sem borda definida.
Sem trocar o desenho de nenhuma roupa e sem vertices novos (a armadura
de aco esta em 4095/4096), este script, so nos vertices de manga e
bracelete:

  - suaviza a malha (Taubin com passo limitado, sem encolher);
  - regulariza o raio em volta do eixo do braco seguindo o perfil da
    propria roupa (o rolo do punho continua rolo, so que limpo), com
    um pouco mais de volume de tecido e a boca do bracelete levemente
    aberta (borda definida), sem furar a pele nem alcancar a mao;
  - recalcula normais suaves por area nesses vertices;
  - sombreia por cor de vertice: topo claro, parte de baixo em sombra,
    vinco do cotovelo, dobras longitudinais discretas na manga, borda
    e tiras do bracelete de couro, brilho de borda no bracelete de
    metal da armadura de aco.

Pesos de osso, UVs, triangulos e pegadas nao mudam. Rodar de novo nao
refina duas vezes (marcador por arquivo).

Uso: python3 tools/refina_mangas.py [--dry-run]
"""
import sys
from collections import defaultdict

import numpy as np

import build_maos as bm

MARCADOR = "/* mangas e braceletes refinados por tools/refina_mangas.py */"

ALVOS = {
    "src/outfit_data.c": [("of_m_" + n, "m") for n in
                          ("hunter", "linen", "wool", "couro", "malha", "aco")],
    "src/outfit_data_f.c": [("of_f_" + n, "f") for n in
                            ("hunter", "linen", "wool", "couro", "malha", "aco")],
    "src/outfit_data_z.c": [("of_m_zumbi", "m")],
}

J = {s: bm.juntas(s) for s in "mf"}


def eixo(sexo, lado):
    j = J[sexo]
    return (j[8], j[9], j[10]) if lado > 0 else (j[32], j[33], j[34])


def centro_raio(p, sexo, lado):
    o, c, pu = eixo(sexo, lado)
    x = abs(p[0])
    xs = np.array([abs(o[0]), abs(c[0]), abs(pu[0])])
    cy = np.interp(x, xs, [o[1], c[1], pu[1]])
    cz = np.interp(x, xs, [o[2], c[2], pu[2]])
    return x, cy, cz, np.hypot(p[1] - cy, p[2] - cz), np.arctan2(p[2] - cz, p[1] - cy)


def refina(base, sexo, pos, nrm, vcol, tri, flg, reg):
    pos = pos.copy()
    vcol = vcol.copy()
    cent = pos[tri].mean(1)
    zona = (np.abs(cent[:, 0]) > 0.13) & (cent[:, 1] > 1.26) & (cent[:, 1] < 1.68)
    pele = ((flg == 8) & (reg == 0)) | ((flg == 64) & (reg == 1))
    luva = (flg == 0) & (reg == 4)
    fivela = (flg == 32) & (reg == 7)
    tecido = zona & ~pele & ~luva & ~fivela & np.isin(reg, [4, 5, 6, 7])
    brace = np.zeros(len(tri), bool)
    for lado in (1, -1):
        _, cot, pu = eixo(sexo, lado)
        ante = (cent[:, 0] * lado > abs(cot[0]) + 0.03) & \
               (cent[:, 0] * lado < abs(pu[0]) + 0.005)
        brace |= tecido & ante & ((reg == 4) | (reg == 7))
    manga = tecido & ~brace

    usados_outros = set(np.unique(tri[~tecido]).tolist())
    cand = set(np.unique(tri[tecido]).tolist())
    moveis = np.array(sorted(
        v for v in cand if v not in usados_outros
        and abs(pos[v, 0]) > 0.13 and 1.26 < pos[v, 1] < 1.68), int)

    adj = defaultdict(set)
    for t in tri[tecido]:
        for a in t:
            for b in t:
                if a != b:
                    adj[a].add(b)

    # raio da pele por posicao no braco, para a manga nao furar a pele
    skin_r = {}
    for lado in (1, -1):
        m = zona & pele & (cent[:, 0] * lado > 0)
        bins = defaultdict(list)
        if m.any():
            for v in np.unique(tri[m]):
                x, cy, cz, r, a = centro_raio(pos[v], sexo, lado)
                bins[round(x, 2)].append(r)
        skin_r[lado] = {k: np.percentile(v, 90) for k, v in bins.items()}

    def raio_pele(x, lado):
        d = skin_r[lado]
        if not d:
            return 0.03
        ks = sorted(d)
        return float(np.interp(x, ks, [d[k] for k in ks]))

    orig = pos.copy()
    eh_brace = np.zeros(len(pos), bool)
    if brace.any():
        eh_brace[np.unique(tri[brace])] = True
    eh_metal = np.zeros(len(pos), bool)
    if (brace & (reg == 7)).any():
        eh_metal[np.unique(tri[brace & (reg == 7)])] = True
    ext = {}
    for lado in (1, -1):
        m = brace & (cent[:, 0] * lado > 0)
        if m.any():
            ext[lado] = (abs(cent[m, 0]).min(), abs(cent[m, 0]).max())

    peso = np.zeros(len(pos))
    for v in moveis:
        lado = 1 if pos[v, 0] > 0 else -1
        o, c, pu = eixo(sexo, lado)
        x = abs(pos[v, 0])
        w = np.clip((x - abs(o[0]) - 0.02) / 0.14, 0, 1)      # ombro
        w *= np.clip((abs(pu[0]) + 0.01 - x) / 0.05, 0, 1)    # pulso
        peso[v] = w

    # suavizacao Taubin com passo limitado (arestas sao longas)
    P = pos.copy()
    for _ in range(10):
        for lam in (0.30, -0.32):
            novo = P.copy()
            for v in moveis:
                nb = list(adj[v])
                if not nb:
                    continue
                passo = lam * peso[v] * (P[nb].mean(0) - P[v])
                pn = np.linalg.norm(passo)
                if pn > 0.0008:
                    passo *= 0.0008 / pn
                novo[v] = P[v] + passo
            P = novo

    # regularizacao radial seguindo o perfil da propria roupa
    for grupo, forca in ((manga, 0.62), (brace, 0.85)):
        if not grupo.any():
            continue
        do_grupo = set(np.unique(tri[grupo]).tolist())
        vs = [v for v in moveis if v in do_grupo]
        for lado in (1, -1):
            vv = [v for v in vs if pos[v, 0] * lado > 0]
            if len(vv) < 8:
                continue
            xs = np.array([abs(P[v, 0]) for v in vv])
            rs = np.array([centro_raio(P[v], sexo, lado)[3] for v in vv])
            bins = np.arange(xs.min(), xs.max() + 0.02, 0.02)
            prof = np.array([
                np.median(rs[(xs >= b) & (xs < b + 0.02)])
                if ((xs >= b) & (xs < b + 0.02)).any() else np.nan
                for b in bins])
            ok = ~np.isnan(prof)
            prof = np.interp(bins, bins[ok], prof[ok])
            prof = np.convolve(np.pad(prof, 1, mode="edge"),
                               [0.25, 0.5, 0.25], "valid")
            alvo = np.interp(xs, bins, prof)
            for v, a in zip(vv, alvo):
                x, cy, cz, r, ang = centro_raio(P[v], sexo, lado)
                if r < 1e-4:
                    continue
                if grupo is manga:
                    extra = 0.0035 * np.sin(np.pi * np.clip((x - 0.18) / 0.45, 0, 1))
                else:
                    x0, x1 = ext.get(lado, (x, x))
                    borda = max(np.exp(-((x - x0) / 0.012) ** 2),
                                np.exp(-((x - x1) / 0.012) ** 2))
                    extra = 0.0026 * borda
                r2 = r + forca * peso[v] * ((a + extra) - r)
                r2 = max(r2, raio_pele(x, lado) + 0.0025)
                r2 = min(r2, centro_raio(orig[v], sexo, lado)[3] + 0.006)
                P[v, 1] = cy + (P[v, 1] - cy) * r2 / r
                P[v, 2] = cz + (P[v, 2] - cz) * r2 / r

    d = P - orig
    dn = np.linalg.norm(d, axis=1)
    esc = np.minimum(1, 0.006 / np.maximum(dn, 1e-9))
    P = orig + d * esc[:, None]
    pos[moveis] = P[moveis]

    # normais suaves por area
    N = np.zeros_like(pos)
    fn = np.cross(pos[tri[:, 1]] - pos[tri[:, 0]],
                  pos[tri[:, 2]] - pos[tri[:, 0]])
    for k in range(3):
        np.add.at(N, tri[:, k], fn)
    N = N / np.maximum(np.linalg.norm(N, axis=1, keepdims=True), 1e-9)
    atual = nrm / 127.0
    mistura = 0.92 * peso[:, None]
    nn = atual * (1 - mistura) + N * mistura
    nn = nn / np.maximum(np.linalg.norm(nn, axis=1, keepdims=True), 1e-9)
    nrm = nrm.copy()
    nrm[moveis] = np.clip(np.round(nn[moveis] * 127), -127, 127)

    # sombreamento por cor de vertice
    for v in moveis:
        lado = 1 if pos[v, 0] > 0 else -1
        x, cy, cz, r, ang = centro_raio(pos[v], sexo, lado)
        _, cot, _ = eixo(sexo, lado)
        dy = (pos[v, 1] - cy) / max(r, 1e-4)
        dz = (pos[v, 2] - cz) / max(r, 1e-4)
        f = 0.94 + 0.09 * max(0.0, dy) - 0.10 * max(0.0, -dy)
        f *= 1.0 - 0.08 * np.exp(-((x - abs(cot[0])) / 0.035) ** 2) * max(0.0, dz)
        if eh_brace[v] and lado in ext:
            x0, x1 = ext[lado]
            borda = max(np.exp(-((x - x0) / 0.010) ** 2),
                        np.exp(-((x - x1) / 0.010) ** 2))
            if eh_metal[v]:
                f *= 1.0 + 0.14 * borda + 0.05 * max(0.0, dy)   # brilho de borda
            else:
                f *= 1.0 - 0.16 * borda                          # borda definida
                f *= 1.0 + 0.05 * np.sin((x - x0) * 220.0)       # tiras
                meio = np.exp(-(((x - (x0 + x1) / 2) / max((x1 - x0) / 2, 0.01)) ** 2))
                f *= 1.0 + 0.06 * meio                           # centro do couro
        else:
            # dobras longitudinais discretas do tecido
            f *= 1.0 + 0.045 * np.sin(3.0 * ang + 1.7) * peso[v]
        vcol[v] = np.clip(vcol[v] * f, 0, 255)

    print("%s: %d vertices de manga/bracelete, deslocamento mediano %.1f mm"
          % (base, len(moveis), np.median(dn[moveis] * esc[moveis]) * 1000))
    return pos, nrm, vcol


def main():
    dry = "--dry-run" in sys.argv
    for arquivo, alvos in ALVOS.items():
        txt = open(arquivo).read()
        if MARCADOR in txt:
            print("%s: ja aplicado, pulando" % arquivo)
            continue
        for base, sexo in alvos:
            suf = "1" if "zumbi" in base else "0"
            pos = bm.numeros(txt, base + "_pos").reshape(-1, 3)
            nrm = bm.numeros(txt, base + "_nrm").reshape(-1, 3)
            vcol = bm.numeros(txt, base + "_vcol").reshape(-1, 3)
            tri = bm.numeros(txt, base + "_tri" + suf).reshape(-1, 3).astype(int)
            flg = bm.numeros(txt, base + "_flg" + suf)
            reg = bm.numeros(txt, base + "_reg" + suf)
            pos, nrm, vcol = refina(base, sexo, pos, nrm, vcol, tri, flg, reg)
            txt = bm.escreve(txt, base + "_pos", pos.ravel(), bm.fnum)
            txt = bm.escreve(txt, base + "_nrm", nrm.ravel(), bm.inum)
            txt = bm.escreve(txt, base + "_vcol", vcol.ravel(), bm.inum)
        if not dry:
            open(arquivo, "w").write(MARCADOR + "\n" + txt)


if __name__ == "__main__":
    main()
