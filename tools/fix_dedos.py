#!/usr/bin/env python3
"""Conserta os dedos dos personagens em src/clip_data.c.

Problema (medido nas poses de mao assadas): quase todos os clipes fora do
combate usavam um punho sintetico dobrado demais -- base ~76 graus e mais
77+77 graus nas juntas (230 graus no total, ponta enterrada na palma) e o
polegar com a ponta dobrada a 87 graus. Parado/andar/braços cruzados virava
punho apertado; no aceno (CLIP_GREET) os dedos abriam ate ~40 graus entre o
indicador e o minimo, finos e em garra; na conversa (CLIP_CHAT) o indicador
apontava a 75 graus dos outros. A mao do modelo ja e longa (23 cm no homem),
entao dedo reto e aberto demais le como garra.

Correcao: troca as poses de mao desses clipes por poses naturais geradas com
tools/maos.py (dedos relativos a mao, como o resto do sistema):
  RELAXADA   mao solta ao lado do corpo (parado desarmado, conversa, morte)
  ABERTA     aceno: dedos juntos, leve curva, polegar natural
  SEGURANDO  pegada moderada (andar/correr/parado armado/sacar): punho frouxo
             que ainda segura arma, sem enterrar as pontas
  CRUZADA    bracos cruzados: dedos segurando o outro braco, sem apertar
  APONTANDO  gesto de conversa: indicador estendido, outros relaxados
Pegadas de combate, arco, adaga e defesa nao sao tocadas.

Uso: python3 tools/fix_dedos.py   (reescreve src/clip_data.c no lugar)
"""
import re
import sys

import numpy as np

import clipc
import maos

RELAXADA = maos.SOLTA
ABERTA = (dict(ind=(16, 20, 10, -4), med=(18, 22, 11, -1), ane=(20, 24, 12, 1),
               min=(22, 26, 13, 3)),
          ((0.84, -0.48, 0.26), (0.88, -0.40, 0.24), (0.94, -0.28, 0.18)))
SEGURANDO = (dict(ind=(48, 52, 34, -2), med=(52, 56, 36, 0), ane=(56, 56, 36, 2),
                  min=(60, 54, 34, 5)),
             ((0.72, -0.62, 0.30), (0.86, -0.50, -0.10), (0.85, -0.05, -0.35)))
CRUZADA = (dict(ind=(36, 44, 30, -2), med=(40, 48, 32, 0), ane=(44, 48, 32, 2),
                min=(48, 46, 30, 5)), maos.SOLTA[1])
APONTANDO = (dict(ind=(4, 6, 4, -2), med=(48, 56, 36, 0), ane=(52, 56, 36, 2),
                  min=(56, 54, 34, 5)),
             ((0.80, -0.40, 0.20), (0.88, -0.30, 0.05), (0.92, -0.15, -0.10)))

# array de poses -> lista de (pose esquerda, pose direita) por pose assada.
# None = manter a pose original daquela mao (ex.: mao do arco).
def rep(pose, n):
    return [(pose, pose)] * n

PLANO = {
    # parado desarmado / conversa / morte: mao solta
    "anim_21_h": rep(RELAXADA, 1), "anim_53_h": rep(RELAXADA, 1),   # RIDLE (+ strafe)
    "anim_8_h": rep(RELAXADA, 3), "anim_40_h": rep(RELAXADA, 3),     # TALK
    "anim_4_h": rep(RELAXADA, 12), "anim_36_h": rep(RELAXADA, 12),   # DEATH
    # aceno: mao aberta com dedos juntos
    "greet_h": rep(ABERTA, 6),
    # conversa com gestos: solta, apontando no gesto forte, solta
    "anim_31_h": [(RELAXADA, RELAXADA), (RELAXADA, RELAXADA),
                  (APONTANDO, RELAXADA), (APONTANDO, RELAXADA),
                  (RELAXADA, RELAXADA), (RELAXADA, RELAXADA),
                  (RELAXADA, RELAXADA), (RELAXADA, RELAXADA),
                  (RELAXADA, RELAXADA)],
    "anim_63_h": [(RELAXADA, RELAXADA), (RELAXADA, RELAXADA),
                  (APONTANDO, RELAXADA), (APONTANDO, RELAXADA),
                  (RELAXADA, RELAXADA), (RELAXADA, RELAXADA),
                  (RELAXADA, RELAXADA), (RELAXADA, RELAXADA),
                  (RELAXADA, RELAXADA)],
    # bracos cruzados
    "ual2_fold_1_h": rep(CRUZADA, 1), "ual2_fold_f_h": rep(CRUZADA, 1),
    # andar/correr/pular/parado armado: pegada moderada, sem punho enterrado
    "cb_id_h": rep(SEGURANDO, 1),
    "anim_1_h": rep(SEGURANDO, 1), "anim_33_h": rep(SEGURANDO, 1),   # WALK
    "anim_2_h": rep(SEGURANDO, 1), "anim_34_h": rep(SEGURANDO, 1),   # RUN
    "anim_7_h": rep(SEGURANDO, 1), "anim_39_h": rep(SEGURANDO, 1),   # SPRINT
    "anim_11_h": rep(SEGURANDO, 4), "anim_43_h": rep(SEGURANDO, 4),  # JUMP
    "anim_12_h": rep(SEGURANDO, 1), "anim_44_h": rep(SEGURANDO, 1),  # FALL
    "anim_13_h": rep(SEGURANDO, 6), "anim_45_h": rep(SEGURANDO, 6),  # LAND
    "orig_m_26_h": rep(SEGURANDO, 1), "orig_m_27_h": rep(SEGURANDO, 1),
    "orig_m_28_h": rep(SEGURANDO, 1), "orig_m_29_h": rep(SEGURANDO, 1),
    "orig_f_26_h": rep(SEGURANDO, 1), "orig_f_27_h": rep(SEGURANDO, 1),
    "orig_f_28_h": rep(SEGURANDO, 1), "orig_f_29_h": rep(SEGURANDO, 1),
    # arco na mao: esquerda segura o arco (mantem), direita solta
    "cb_wd_h": [(None, RELAXADA)],
    "cb_w0_h": [(None, RELAXADA)], "cb_w1_h": [(None, RELAXADA)],
    "cb_w2_h": [(None, RELAXADA)], "cb_w3_h": [(None, RELAXADA)],
}


def juntas(sexo):
    txt = open("src/clip_data.c").read()
    m = re.search(r"skin_jpos_%s\[\d+\] = \{(.*?)\};" % sexo, txt, re.S)
    return np.array([float(x) for x in re.findall(r"-?[\d.]+", m.group(1))]).reshape(-1, 3)


def pose_q(J, esquerda, direita, original):
    """(30,4) quaternios das duas maos; pose None mantem a original daquela mao."""
    q = np.array(original, float).reshape(30, 4) / 32767.0
    for lado, pose in (("l", esquerda), ("r", direita)):
        if pose is None:
            continue
        H = maos.mao(J, lado, *pose)
        q[0:15] = clipc.quat(H) if lado == "l" else q[0:15]
        if lado == "r":
            q[15:30] = clipc.quat(H)
    return np.round(q * 32767).astype(int)


def main():
    txt = open("src/clip_data.c").read()
    J = {"m": juntas("m"), "f": juntas("f")}
    for nome, poses in PLANO.items():
        m = re.search(r"(static const short %s\[(\d+)\] = \{)(.*?)(\};)" % nome, txt, re.S)
        if not m:
            sys.exit("array nao encontrado: " + nome)
        orig = np.array([int(x) for x in re.findall(r"-?\d+", m.group(3))])
        n = len(orig) // 120
        if n != len(poses):
            sys.exit("%s: %d poses assadas, plano tem %d" % (nome, n, len(poses)))
        sexo = "f" if nome in ("anim_33_h", "anim_34_h", "anim_36_h", "anim_39_h",
                               "anim_40_h", "anim_43_h", "anim_44_h", "anim_45_h",
                               "anim_53_h", "anim_63_h", "ual2_fold_f_h") or \
            nome.startswith("orig_f_") else "m"
        novo = np.concatenate([pose_q(J[sexo], e, d, orig[i * 120:(i + 1) * 120]).ravel()
                               for i, (e, d) in enumerate(poses)])
        corpo = ",\n".join(",".join(str(v) for v in novo[i:i + 16])
                           for i in range(0, len(novo), 16))
        txt = txt[:m.start()] + m.group(1) + "\n" + corpo + ",\n" + m.group(4) + txt[m.end():]
        print("%s: %d pose(s) refeitas" % (nome, n))
    open("src/clip_data.c", "w").write(txt)


if __name__ == "__main__":
    main()
