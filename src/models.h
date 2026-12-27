#ifndef MODELS_H
#define MODELS_H

#include "mathx.h"

/* pose de animacao de um humanoide */
typedef struct {
    float walk;      /* fase do passo */
    float move;      /* 0..1 intensidade do andar */
    float atk;       /* -1 = sem ataque; 0..1 progresso do golpe */
    float cast;      /* 0..1 conjurando */
    float hurt;      /* > 0 pisca vermelho */
    float time;
} Pose;

void mdl_player(V3 pos, float yaw, const Pose *p);
void mdl_npc(V3 pos, float yaw, const Pose *p);
void mdl_draugr(V3 pos, float yaw, const Pose *p, int boss);
void mdl_wolf(V3 pos, float yaw, const Pose *p, int aggro, float lunge);
void mdl_chest(V3 pos, float yaw, int opened);
/* carroca medieval de duas rodas (a da direita, +x local, quebrada e torta); frente = +z local (varais) */
void mdl_cart(V3 pos, float yaw);
/* pedra grande para encostar (cacar ferido dos encontros) */
void mdl_rock(V3 pos, float yaw, float s);

#endif
