"""Textura de rocha da caverna a partir da foto de referencia do Antonio.

Recorta pedacos da pedra cinza do arco da foto, monta um retalho de
256x256 com mistura suave entre os pedacos e fecha as bordas com
desvanecimento cruzado (wrap), para repetir sem emenda. O resultado
vai para assets/textures/caverock.png; quem assa no jogo (128x128,
modo "mod": detalhe modulando a cor do vertice) e tools/build_textures.py.

uso: python3 tools/make_cave_texture.py <foto.jpg> [saida.png]
"""
import os
import sys

import numpy as np
from PIL import Image, ImageFilter

# regioes de pedra da foto (736x1308): arco de cima, pilar esquerdo, pilar direito
ROCK_BOXES = [(150, 400, 560, 590), (105, 450, 345, 790), (520, 430, 725, 790),
              (120, 380, 420, 560), (430, 390, 700, 560)]


def patch_ok(p):
    lum = p @ np.array([0.3, 0.59, 0.11])
    green = p[..., 1] - 0.5 * (p[..., 0] + p[..., 2])
    return lum.mean() > 58 and (lum < 22).mean() < 0.08 and (green > 26).mean() < 0.16


def main():
    src = sys.argv[1]
    out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "assets", "textures", "caverock.png")
    im = np.asarray(Image.open(src).convert("RGB"), float)
    rng = np.random.default_rng(20261227)
    n = 256
    base = np.asarray(Image.fromarray(im[400:660, 130:610].astype(np.uint8)).resize((n, n)), float)
    acc = base.copy()
    wsum = np.ones((n, n))
    # retalho de pedacos sobrepostos com janela suave (sem costura dura entre eles)
    for _ in range(1600):
        box = ROCK_BOXES[rng.integers(len(ROCK_BOXES))]
        pw = int(rng.integers(38, 92))
        ph = int(rng.integers(38, 92))
        x0 = int(rng.integers(box[0], max(box[0] + 1, box[2] - pw)))
        y0 = int(rng.integers(box[1], max(box[1] + 1, box[3] - ph)))
        p = im[y0:y0 + ph, x0:x0 + pw]
        if p.shape[0] != ph or p.shape[1] != pw or not patch_ok(p):
            continue
        if rng.random() < 0.5:
            p = p[:, ::-1]
        if rng.random() < 0.35:
            p = p[::-1]
        p = np.asarray(Image.fromarray(p.astype(np.uint8)).resize((pw, ph)), float)
        wy = np.hanning(ph)[:, None]
        wx = np.hanning(pw)[None, :]
        w = 0.30 + 0.70 * (wy * wx) ** 0.7
        dx, dy = int(rng.integers(0, n)), int(rng.integers(0, n))
        ys = (dy + np.arange(ph)) % n
        xs = (dx + np.arange(pw)) % n
        acc[np.ix_(ys, xs)] += p * w[..., None]
        wsum[np.ix_(ys, xs)] += w
    tile = acc / np.maximum(wsum[..., None], 1e-6)
    # fecha as bordas: mistura a imagem deslocada de meia volta nas faixas de borda
    for axis in (0, 1):
        rolled = np.roll(tile, n // 2, axis=axis)
        t = np.linspace(0, 1, n)
        fade = np.clip(1.0 - np.minimum(t, 1 - t) * 4.0, 0, 1) ** 2 * 0.5
        shape = (n, 1, 1) if axis == 0 else (1, n, 1)
        tile = tile * (1 - fade.reshape(shape)) + rolled * fade.reshape(shape)
    # clareia um pouco (a foto e sombria; a cor final vem do vertice) e realca o detalhe
    tile = np.clip((tile - tile.mean()) * 1.18 + 132.0, 0, 255)
    img = Image.fromarray(np.round(tile).astype(np.uint8)).filter(
        ImageFilter.UnsharpMask(radius=2, percent=85, threshold=2))
    img.save(out)
    print("caverock:", out, img.size)


if __name__ == "__main__":
    main()
