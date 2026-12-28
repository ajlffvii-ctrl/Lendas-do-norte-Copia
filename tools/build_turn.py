#!/usr/bin/env python3
"""Animacao de girar no lugar (Mixamo "Turning") -> clipes CLIP_TURN_R/CLIP_TURN_L do jogo.

Uso: python3 tools/build_turn.py <Turning.fbx>
Imprime as listas C (colar em src/clip_data.c antes das tabelas *_clips) e a tabela
de angulo do quadril (turn_theta) usada por src/game.c para girar o NPC junto.

Como funciona: o giro do quadril do clipe e retirado de todos os ossos (o corpo
fica "de frente" no clipe) e devolvido pelo jogo no yaw do NPC, seguindo
turn_theta. Assim os pes plantados no chao nao deslizam: o resultado no mundo
e exatamente a animacao original. O clipe original gira para a direita
(~37 graus); o da esquerda e o espelho dele.
"""
import re
import sys

import numpy as np

import clipc
import fbxscene

# osso do jogo (indice em clipc.CORE) -> osso do Mixamo
MAP = ["Hips", "Spine", "Spine1", "Spine2", "Neck", "Head",
       "LeftShoulder", "LeftArm", "LeftForeArm", "LeftHand",
       "RightShoulder", "RightArm", "RightForeArm", "RightHand",
       "LeftUpLeg", "LeftLeg", "LeftFoot", "LeftToeBase",
       "RightUpLeg", "RightLeg", "RightFoot", "RightToeBase"]
# dedos do jogo (clipc.FING): indicador, medio, anelar, minimo, polegar (3 de cada)
FING_MAP = []
for side in ("Left", "Right"):
    for finger in ("Index", "Middle", "Ring", "Pinky", "Thumb"):
        FING_MAP += ["%sHand%s%d" % (side, finger, k) for k in (1, 2, 3)]

T_END = 2.2          # depois disso o corpo so assenta parado
FPS = 30.0


def juntas_m():
    txt = open("src/clip_data.c").read()
    m = re.search(r"skin_jpos_m\[\d+\] = \{(.*?)\};", txt, re.S)
    return np.array([float(x) for x in re.findall(r"-?[\d.]+", m.group(1))]).reshape(-1, 3)


def ry(a):
    c, s = np.cos(a), np.sin(a)
    return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])


def main(path):
    s = fbxscene.Scene(path)
    data, tmax = list(s.anim_stacks().values())[0]
    ids = {s.name(i).replace("mixamorig:", ""): i for i in s.models}
    J = juntas_m()
    clipc._J["m"] = (None, J)

    def delta(bone, t):
        """giro no mundo em relacao a pose de repouso (T) do Mixamo"""
        G = s.global_m(ids[bone], data, t)[:3, :3]
        R0 = s.global_m(ids[bone])[:3, :3]
        return G @ R0.T

    times = np.arange(0, T_END + 1e-6, 1.0 / FPS)
    n = len(times)
    # angulo do quadril ao longo do clipe (rad, relativo ao inicio)
    theta = np.zeros(n)
    for k, t in enumerate(times):
        H = s.global_m(ids["Hips"], data, t)
        theta[k] = np.arctan2(H[0, 2], H[2, 2])
    theta -= theta[0]
    theta = np.unwrap(theta)

    q = np.zeros((n, 22, 4))
    p = np.zeros((n, 3))
    F = np.zeros((n, 30, 4))
    hip0 = s.global_m(ids["Hips"], data, 0)[:3, 3] * 0.01
    for k, t in enumerate(times):
        un = ry(-theta[k])                       # retira o giro do corpo
        for c, bone in enumerate(MAP):
            q[k, c] = clipc.quat(un @ delta(bone, t))
        hip = s.global_m(ids["Hips"], data, t)[:3, 3] * 0.01
        p[k] = un @ (hip - hip0) + J[1] + np.array([0.0, -0.055, -0.02])
        for side, hand in enumerate(("LeftHand", "RightHand")):
            dh = delta(hand, t)
            for j in range(15):
                df = delta(FING_MAP[side * 15 + j], t)
                F[k, side * 15 + j] = clipc.quat(dh.T @ df)

    # pes no chao? (articulacao do dedo do pe, ossos 58 e 63 -> CORE 17 e 21)
    R, P = clipc.cadeia(q, p, J)
    for c, nome in ((16, "tornozelo E"), (17, "dedo E"), (20, "tornozelo D"), (21, "dedo D")):
        print("%s: altura %.3f..%.3f" % (nome, P[:, c, 1].min(), P[:, c, 1].max()), file=sys.stderr)
    print("duracao %.2fs, giro total %.1f graus" % (T_END, np.degrees(theta[-1])), file=sys.stderr)

    def espelha(q, p, F):
        """espelho esquerda<->direita: (w,x,y,z)->(w,x,-y,-z) e troca os lados"""
        # tronco/cabeca (0-5) ficam; bracos 6-9 <-> 10-13; pernas 14-17 <-> 18-21.
        # (range(10) aqui duplicava os bracos: 26 ossos, passo 107 em vez de 91,
        #  e o jogo lia os quadros desalinhados -> o NPC saia voando de cambalhota)
        troca = list(range(6)) + [10, 11, 12, 13, 6, 7, 8, 9, 18, 19, 20, 21, 14, 15, 16, 17]
        assert len(troca) == 22 and sorted(troca) == list(range(22))
        q2 = q[:, troca].copy()
        q2[..., 2] *= -1
        q2[..., 3] *= -1
        p2 = p * np.array([-1.0, 1.0, 1.0])
        F2 = np.concatenate([F[:, 15:], F[:, :15]], 1).copy()
        F2[..., 2] *= -1
        F2[..., 3] *= -1
        return q2, p2, F2

    out = clipc.Saida()
    entries = {}
    for nome, (qq, pp, FF) in (("turn_r", (q, p, F)), ("turn_l", espelha(q, p, F))):
        c = clipc.compacta(np.zeros((n, 65, 4, 4)), times, False, "m", qp=(qq, pp), F=FF)
        entries[nome] = out.clipe(nome, c)
        print("%s: %d quadros" % (nome, c["n"]), file=sys.stderr)
    # angulo do quadril a cada 100 ms (milirradianos), para o jogo girar o NPC junto
    th = [int(round(theta[min(n - 1, int(round(k * 0.1 * FPS)))] * 1000)) for k in range(int(T_END * 10) + 1)]
    out.lista("short", "turn_theta_r", th)
    out.lista("short", "turn_theta_l", [-v for v in th])
    print("\n".join(out.txt))
    print("/* entradas: R %s  L %s */" % (entries["turn_r"], entries["turn_l"]))


if __name__ == "__main__":
    main(sys.argv[1])
