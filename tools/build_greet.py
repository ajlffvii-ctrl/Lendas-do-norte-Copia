#!/usr/bin/env python3
"""Animacao de cumprimento (Mixamo "Standing Greeting") -> clipe CLIP_GREET do jogo.

Uso: python3 tools/build_greet.py <Standing_Greeting.fbx>
Imprime as listas C (colar em src/clip_data.c antes das tabelas *_clips, no
lugar das antigas anim_30/anim_62) e a entrada para as tabelas do homem e da
mulher (a mulher usa o mesmo clipe com own=0, que ajusta a altura do quadril;
o draugr mantem o placeholder, morto-vivo nao cumprimenta).

O FBX tem 5,1 s: ~1,1 s parado, levanta a mao direita e acena, abaixa e
volta a ficar parado. O clipe do jogo usa so o trecho util (1,0-4,6 s) e
toca a 1,25x em src/game.c (GREET_TIME/GREET_SPEED), ~2,9 s no total.
Retarget igual ao do giro (tools/build_turn.py): giro no mundo em relacao a
pose T do Mixamo, dedos em relacao a mao.
"""
import re
import sys

import numpy as np

import clipc
import fbxscene

MAP = ["Hips", "Spine", "Spine1", "Spine2", "Neck", "Head",
       "LeftShoulder", "LeftArm", "LeftForeArm", "LeftHand",
       "RightShoulder", "RightArm", "RightForeArm", "RightHand",
       "LeftUpLeg", "LeftLeg", "LeftFoot", "LeftToeBase",
       "RightUpLeg", "RightLeg", "RightFoot", "RightToeBase"]
FING_MAP = []
for side in ("Left", "Right"):
    for finger in ("Index", "Middle", "Ring", "Pinky", "Thumb"):
        FING_MAP += ["%sHand%s%d" % (side, finger, k) for k in (1, 2, 3)]

T0, T1 = 1.0, 4.6        # trecho util: levanta a mao, acena e abaixa
FPS = 30.0


def juntas_m():
    txt = open("src/clip_data.c").read()
    m = re.search(r"skin_jpos_m\[\d+\] = \{(.*?)\};", txt, re.S)
    return np.array([float(x) for x in re.findall(r"-?[\d.]+", m.group(1))]).reshape(-1, 3)


def main(path):
    s = fbxscene.Scene(path)
    data, tmax = list(s.anim_stacks().values())[0]
    ids = {s.name(i).replace("mixamorig:", ""): i for i in s.models}
    J = juntas_m()
    clipc._J["m"] = (None, J)

    def delta(bone, t):
        G = s.global_m(ids[bone], data, t)[:3, :3]
        R0 = s.global_m(ids[bone])[:3, :3]
        return G @ R0.T

    times = np.arange(T0, T1 + 1e-6, 1.0 / FPS)
    n = len(times)
    q = np.zeros((n, 22, 4))
    p = np.zeros((n, 3))
    F = np.zeros((n, 30, 4))
    hip0 = s.global_m(ids["Hips"], data, T0)[:3, 3] * 0.01
    for k, t in enumerate(times):
        for c, bone in enumerate(MAP):
            q[k, c] = clipc.quat(delta(bone, t))
        hip = s.global_m(ids["Hips"], data, t)[:3, 3] * 0.01
        p[k] = (hip - hip0) + J[1] + np.array([0.0, -0.012, -0.02])  # dedo do pe na altura da pose de ligacao (~0,015 m)
        for side, hand in enumerate(("LeftHand", "RightHand")):
            dh = delta(hand, t)
            for j in range(15):
                df = delta(FING_MAP[side * 15 + j], t)
                F[k, side * 15 + j] = clipc.quat(dh.T @ df)

    R, P = clipc.cadeia(q, p, J)
    for c, nome in ((5, "cabeca"), (9, "mao E"), (13, "mao D"),
                    (16, "tornozelo E"), (17, "dedo E"), (20, "tornozelo D"), (21, "dedo D")):
        print("%s: altura %.3f..%.3f" % (nome, P[:, c, 1].min(), P[:, c, 1].max()), file=sys.stderr)
    print("fbx %.2fs, trecho %.2f-%.2fs (%.2fs)" % (tmax, T0, T1, T1 - T0), file=sys.stderr)

    out = clipc.Saida()
    c = clipc.compacta(np.zeros((n, 65, 4, 4)), times - T0, False, "m", qp=(q, p), F=F, proprio=0, tolk=2.0)
    entry = out.clipe("greet", c)
    print("greet: %d quadros, duracao %d ms" % (c["n"], c["ms"][-1]), file=sys.stderr)
    print("\n".join(out.txt))
    print("/* entrada (homem e mulher): %s */" % entry)


if __name__ == "__main__":
    main(sys.argv[1])
