#!/usr/bin/env python3
"""Encurta e engrossa os dedos do MODELO (geometria), sem mexer nas animacoes.

O problema apontado pelo Antonio nao era a pose: a malha dos Universal Base
Characters tem dedos longos e afunilados ate uma ponta fina (na mulher o dedo
medio e ate mais longo que a palma). Este script deforma so os vertices dos
dedos, na pose de ligacao, nos dados ja assados:

  - encurta ao longo do eixo de cada dedo, mais na falange da ponta do que na
    base (a base/knuckle nao sai do lugar, entao a pegada de arma/escudo/arco
    e as ancoras nao mudam);
  - engrossa a secao, mais na espessura (dorso-palma) do que na largura, para
    os dedos vizinhos nao se fundirem; a ponta fica rombuda em vez de fina;
  - ajusta as normais dos vertices mexidos pela mesma deformacao.

Vale para todas as malhas que trazem as maos: corpo do heroi (perto e longe,
homem e mulher), as 12 roupas de tecido (heroi, moradores e bandidos vestem
essas malhas inteiras) e o morto-vivo. Os ossos-folha das pontas (14, 18, 22,
26, 30 e os da direita) NAO sao usados como criterio: no jogo eles foram
reaproveitados como ancoras de tecido (manga, aba do cinto) longe da mao; o
criterio e distancia ao eixo do dedo + peso num osso do dedo (ou na mao, na
parte distal, para pegar a membrana entre os dedos).

Uso: python3 tools/fix_dedos_modelo.py [--dry-run]
Rodar de novo nao deforma duas vezes: cada arquivo ganha um marcador; se os
dados forem regenerados (marcador some), o script volta a aplicar.
"""
import re
import sys

import numpy as np

MARCADOR = "/* dedos do modelo encurtados/engrossados por tools/fix_dedos_modelo.py */"

# arquivo -> [(base do array, sexo)] ; sexo define as articulacoes (clip_data.c)
ALVOS = {
    "src/skin_data.c": [("hero_m_c0_l0", "m"), ("hero_m_c0_l1", "m")],
    "src/skin_data_b.c": [("hero_f_c0_l0", "f")],
    "src/skin_data_c.c": [("hero_f_c0_l1", "f")],
    "src/outfit_data.c": [("of_m_" + n, "m") for n in
                          ("hunter", "linen", "wool", "couro", "malha", "aco")],
    "src/outfit_data_f.c": [("of_f_" + n, "f") for n in
                            ("hunter", "linen", "wool", "couro", "malha", "aco")],
    "src/outfit_data_z.c": [("of_m_zumbi", "m")],
}

# cadeias: (osso da base, osso da mao); articulacoes base..ponta sao base..base+3
CADEIAS = [(b, 10) for b in (11, 15, 19, 23, 27)] + \
          [(b, 34) for b in (35, 39, 43, 47, 51)]
POLEGAR = (27, 51)

# encurtamento por trecho do dedo (u = 0 na base, 1 na articulacao da ponta):
# (limite do trecho, escala homem, escala mulher). A mulher encurta mais
# porque a palma dela e menor mas os dedos vieram do mesmo tamanho.
TRECHOS = [(0.38, 0.94, 0.89), (0.70, 0.88, 0.80), (9.9, 0.78, 0.68)]
# espessura (raio) conforme u: (u, fator largura, fator espessura dorso-palma)
RAIO = [(0.0, 1.05, 1.08), (0.4, 1.12, 1.20), (0.75, 1.17, 1.32), (1.15, 1.22, 1.44)]


def juntas(sexo):
    txt = open("src/clip_data.c").read()
    m = re.search(r"skin_jpos_%s\[\d+\] = \{(.*?)\};" % sexo, txt, re.S)
    return np.array([float(x) for x in re.findall(r"-?[\d.]+", m.group(1))]).reshape(-1, 3)


def acha(txt, nome):
    m = re.search(r"(?:static )?const [^=]*? %s\[(\d+)\] = \{(.*?)\};" % re.escape(nome),
                  txt, re.S)
    if not m:
        sys.exit("array nao encontrado: " + nome)
    return m


def numeros(txt, nome):
    m = acha(txt, nome)
    return np.array([float(x.rstrip("f")) for x in
                     re.findall(r"-?\d+(?:\.\d+)?(?:e[-+]?\d+)?f?", m.group(2))])


def troca(txt, nome, valores, fmt):
    """Reescreve os numeros do array no lugar, mantendo o layout do arquivo."""
    m = acha(txt, nome)
    corpo = m.group(2)
    it = iter(valores)
    novo = re.sub(r"-?\d+(?:\.\d+)?(?:e[-+]?\d+)?f?",
                  lambda _: fmt(next(it)), corpo)
    return txt[:m.start(2)] + novo + txt[m.end(2):]


def encurta(u, sexo, polegar):
    """u ao longo do dedo -> u novo (continuo, base parada)."""
    if u <= 0:
        return u
    extra = 0.05 if polegar else 0.0
    saida, anterior = 0.0, 0.0
    for limite, em, ef in TRECHOS:
        escala = (em if sexo == "m" else ef) + extra
        fim = min(u, limite)
        if fim > anterior:
            saida += (fim - anterior) * escala
        anterior = limite
        if u <= limite:
            break
    return saida


def raio(u):
    if u <= RAIO[0][0]:
        return RAIO[0][1], RAIO[0][2]
    for (u0, l0, e0), (u1, l1, e1) in zip(RAIO, RAIO[1:]):
        if u <= u1:
            k = (u - u0) / (u1 - u0)
            return l0 + (l1 - l0) * k, e0 + (e1 - e0) * k
    return RAIO[-1][1], RAIO[-1][2]


def deforma(pos, nrm, wb, sexo, J):
    """pos/nrm (n,3), wb (n,2) -> (pos, nrm, quantos vertices mexidos)."""
    pos = pos.copy()
    nrm = nrm.copy()
    mexidos = 0
    for i in range(len(pos)):
        p = pos[i]
        melhor = None
        for base, mao in CADEIAS:
            A, B = J[base], J[base + 3]
            eixo = B - A
            u = float((p - A) @ eixo / (eixo @ eixo))
            if u < -0.05 or u > 1.30:
                continue
            centro = A + eixo * u
            radial = p - centro
            d = float(np.linalg.norm(radial))
            if d > 0.024:
                continue
            ossos = set(int(x) for x in wb[i])
            do_dedo = bool(ossos & {base, base + 1, base + 2})
            da_mao = mao in ossos and u > 0.15 and base not in POLEGAR
            if not (do_dedo or da_mao):
                continue
            if melhor is None or d < melhor[0]:
                melhor = (d, base, A, eixo, u, centro, radial)
        if melhor is None:
            continue
        _, base, A, eixo, u, centro, radial = melhor
        polegar = base in POLEGAR
        u2 = encurta(u, sexo, polegar)
        larg, esp = raio(u)
        # radial novo: largura pelo fator menor; a componente dorso-palma
        # (y na pose de ligacao) pelo fator maior, para nao fundir vizinhos
        radial2 = radial * larg
        radial2[1] = radial[1] * esp
        pos[i] = A + eixo * u2 + radial2
        # normal pela deformacao inversa: eixo encurtou, raio engrossou
        n = nrm[i].astype(float)
        if np.linalg.norm(n) > 0:
            ax = eixo / np.linalg.norm(eixo)
            axial = ax * (n @ ax)
            resto = n - axial
            escala_axial = (encurta(u + 0.01, sexo, polegar) - u2) / 0.01 if u > 0 else 1.0
            resto2 = resto / larg
            resto2[1] = resto[1] / esp
            n2 = axial / max(escala_axial, 0.3) + resto2
            n2 = n2 / np.linalg.norm(n2) * 127.0
            nrm[i] = np.clip(np.round(n2), -127, 127)
        mexidos += 1
    return pos, nrm, mexidos


def main():
    dry = "--dry-run" in sys.argv
    J = {s: juntas(s) for s in "mf"}
    for arquivo, alvos in ALVOS.items():
        txt = open(arquivo).read()
        if MARCADOR in txt:
            print("%s: ja aplicado, pulando" % arquivo)
            continue
        for base, sexo in alvos:
            pos = numeros(txt, base + "_pos").reshape(-1, 3)
            nrm = numeros(txt, base + "_nrm").reshape(-1, 3)
            wb = numeros(txt, base + "_wb").reshape(-1, 2)
            if not (len(pos) == len(nrm) == len(wb)):
                sys.exit("%s: tamanhos nao batem" % base)
            pos2, nrm2, n = deforma(pos, nrm, wb, sexo, J[sexo])
            maior = float(np.linalg.norm(pos2 - pos, axis=1).max()) if n else 0.0
            print("%s (%s): %d vertices de dedo, maior deslocamento %.1f mm"
                  % (base, sexo, n, maior * 1000))
            if not dry:
                txt = troca(txt, base + "_pos", pos2.ravel(),
                            lambda v: "%.5ff" % v)
                txt = troca(txt, base + "_nrm", nrm2.ravel(),
                            lambda v: str(int(v)))
        if not dry:
            txt = MARCADOR + "\n" + txt
            open(arquivo, "w").write(txt)


if __name__ == "__main__":
    main()
