/*
 * ============================================================================
 *  NaviPark - 3D Smart Parking System (C / OpenGL / freeglut)
 * ============================================================================
 *
 *  BUILD
 *    Linux   : gcc navipark.c -o navipark -lGL -lGLU -lglut -lm
 *    Windows : gcc navipark.c -o navipark.exe -lfreeglut -lopengl32 -lglu32 -lm
 *    Ubuntu deps: sudo apt install freeglut3-dev libglu1-mesa-dev
 *
 *  CONTROLS
 *    LEFT / RIGHT   : move the slot selector (A1..A8, B1..B8, C1..C8)
 *    UP             : create a NEW car at the entry gate and park it
 *                     (goes to the selected slot if free, else nearest free)
 *    DOWN           : remove the car parked in the selected slot (it exits)
 *    PAGE UP / DOWN : jump the selector one row up / down
 *    Mouse drag     : orbit camera       Mouse wheel : zoom
 *    R : reset camera   E : emergency evacuation   P : save screenshot (PPM)
 *    ESC : quit
 *
 *  LAYOUT (3 rows x 8 columns = 24 slots)
 *    Row A (far)   : 8 standard          Row B (middle): 8 standard
 *    Row C (near entry) : 2 accessible | 2 standard | 4 EV charging
 *    One-way traffic: Entry -> lane C -> side connector -> lane A/B -> Exit
 * ============================================================================
 */

#include <GL/freeglut.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PI 3.14159265f

/* ------------------------------ configuration ---------------------------- */
#define ROWS 3
#define COLS 8
#define NSLOT (ROWS * COLS)
#define MAXCARS 64
#define MAXWP 8
#define PREFILL 8 /* cars already parked when the program starts */

#define SLOT_W 3.0f
#define SLOT_L 5.5f
#define SLOT_PITCH 4.0f
#define SLOT_X0 (-14.0f)

static const float ROW_Z[ROWS] = {-10.75f, -0.25f, 5.25f};

/* driving lanes (z for horizontal lanes, x for the side connector) */
#define LANE1_IN (-6.5f)  /* upper aisle, westbound (towards slots)  */
#define LANE1_OUT (-4.0f) /* upper aisle, eastbound (leaving)        */
#define LANE2_IN 9.5f     /* lower aisle, eastbound (arriving)       */
#define LANE2_OUT 11.5f   /* lower aisle, eastbound (leaving)        */
#define CONN_IN_X 17.5f   /* connector going north (arriving)        */
#define CONN_OUT_X 19.5f /* connector going south (leaving) + exit  */
#define ENTRY_X (-12.0f)
#define EXIT_X 19.5f
#define GATE_Z 17.0f
#define SPAWN_Z 22.0f

enum { SLOT_FREE = 0, SLOT_RESERVED, SLOT_OCCUPIED, SLOT_LEAVING };
enum { T_STD = 0, T_EV, T_ACC };
enum { CAR_ARRIVING = 0, CAR_PARKED, CAR_LEAVING };

typedef struct {
    float x, z;
} Pt;

typedef struct {
    int active, state, slot, cur, nwp;
    float x, z, h; /* position and heading (deg) ; forward = (sin h, cos h) */
    float r, g, b;
    Pt wp[MAXWP];
    unsigned char rev[MAXWP]; /* 1 = drive this leg in reverse */
} Car;

/* ------------------------------- global state ---------------------------- */
static Car cars[MAXCARS];
static int slotState[NSLOT];
static int slotCar[NSLOT];
static int selSlot = 0;
static int emergency = 0;
static float evacTimer = 0.0f;
static float animTime = 0.0f;
static float gateAng[2] = {0.0f, 0.0f}; /* 0 = entry, 1 = exit */

static char msg[160] = "Welcome to NaviPark. UP = park a car, DOWN = remove car.";
static float msgTimer = 6.0f;

static float winW = 1280.0f, winH = 800.0f;
static float camYaw = -12.0f, camPitch = 48.0f, camR = 56.0f;
static int dragging = 0, lastMX = 0, lastMY = 0;
static GLUquadric *quad;

static const float CAR_COLORS[8][3] = {
    {0.80f, 0.10f, 0.10f}, {0.10f, 0.25f, 0.75f}, {0.85f, 0.85f, 0.88f},
    {0.15f, 0.15f, 0.17f}, {0.90f, 0.70f, 0.10f}, {0.55f, 0.58f, 0.62f},
    {0.10f, 0.50f, 0.35f}, {0.60f, 0.20f, 0.60f}};

/* ============================== helpers =================================== */
static void setMsg(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(msg, sizeof(msg), fmt, ap);
    va_end(ap);
    msgTimer = 4.5f;
}

static float slotX(int s) { return SLOT_X0 + (s % COLS) * SLOT_PITCH; }
static float slotZ(int s) { return ROW_Z[s / COLS]; }
static float slotHeading(int s) { return (s / COLS == 1) ? 0.0f : 180.0f; }

static int slotTypeOf(int s) {
    int r = s / COLS, c = s % COLS;
    if (r == 2) {
        if (c < 2) return T_ACC;
        if (c >= 4) return T_EV;
    }
    return T_STD;
}

static const char *typeName(int t) {
    return t == T_EV ? "EV" : (t == T_ACC ? "Accessible" : "Standard");
}

static void slotName(int s, char *out) { sprintf(out, "%c%d", 'A' + s / COLS, s % COLS + 1); }

static float angDiff(float a, float b) {
    float d = fmodf(b - a, 360.0f);
    if (d > 180.0f) d -= 360.0f;
    if (d < -180.0f) d += 360.0f;
    return d;
}

/* ============================ route planning ============================== */
/* waypoints from the entry gate to slot s (returns count) */
static int buildInbound(int s, Pt *p) {
    int n = 0, r = s / COLS;
    float sx = slotX(s), sz = slotZ(s);
    p[n].x = ENTRY_X; p[n].z = LANE2_IN; n++;
    if (r == 2) {
        p[n].x = sx; p[n].z = LANE2_IN; n++;
    } else {
        p[n].x = CONN_IN_X; p[n].z = LANE2_IN; n++;
        p[n].x = CONN_IN_X; p[n].z = LANE1_IN; n++;
        p[n].x = sx; p[n].z = LANE1_IN; n++;
    }
    p[n].x = sx; p[n].z = sz; n++;
    return n;
}

/* waypoints from slot s to the exit gate; first leg is driven in reverse */
static int buildOutbound(int s, Pt *p, unsigned char *rev) {
    int n = 0, r = s / COLS;
    float sx = slotX(s);
    memset(rev, 0, MAXWP);
    if (r == 2) {
        rev[n] = 1; p[n].x = sx; p[n].z = LANE2_OUT; n++;
        p[n].x = CONN_OUT_X; p[n].z = LANE2_OUT; n++;
    } else {
        rev[n] = 1; p[n].x = sx; p[n].z = LANE1_OUT; n++;
        p[n].x = CONN_OUT_X; p[n].z = LANE1_OUT; n++;
    }
    p[n].x = EXIT_X; p[n].z = SPAWN_Z; n++;
    return n;
}

static float routeLength(int s) {
    Pt p[MAXWP];
    int n = buildInbound(s, p), i;
    float L = 0.0f, px = ENTRY_X, pz = SPAWN_Z;
    for (i = 0; i < n; i++) {
        float dx = p[i].x - px, dz = p[i].z - pz;
        L += sqrtf(dx * dx + dz * dz);
        px = p[i].x; pz = p[i].z;
    }
    return L;
}

static int nearestFreeSlot(void) {
    int s, best = -1;
    float bd = 1e9f;
    for (s = 0; s < NSLOT; s++) {
        if (slotState[s] != SLOT_FREE) continue;
        float d = routeLength(s);
        if (d < bd) { bd = d; best = s; }
    }
    return best;
}

/* ============================ simulation logic ============================ */
static int freeCarIndex(void) {
    int i;
    for (i = 0; i < MAXCARS; i++)
        if (!cars[i].active) return i;
    return -1;
}

static void pickColor(Car *c) {
    int k = rand() % 8;
    c->r = CAR_COLORS[k][0]; c->g = CAR_COLORS[k][1]; c->b = CAR_COLORS[k][2];
}

static int entryBlocked(void) {
    int i;
    for (i = 0; i < MAXCARS; i++) {
        if (!cars[i].active || cars[i].state == CAR_PARKED) continue;
        float dx = cars[i].x - ENTRY_X, dz = cars[i].z - SPAWN_Z;
        if (dx * dx + dz * dz < 6.0f * 6.0f) return 1;
    }
    return 0;
}

/* UP key: create a car and send it to a slot */
static void parkNewCar(void) {
    char nm[8];
    int target, ci;
    Car *c;
    if (emergency) { setMsg("Emergency mode active - entry gate is closed."); return; }
    if (entryBlocked()) { setMsg("Entry gate busy - wait for the previous car to move on."); return; }
    ci = freeCarIndex();
    if (ci < 0) { setMsg("Too many cars in the simulation."); return; }

    if (slotState[selSlot] == SLOT_FREE) target = selSlot;
    else target = nearestFreeSlot();
    if (target < 0) { setMsg("PARKING FULL - no free slot available."); return; }

    c = &cars[ci];
    memset(c, 0, sizeof(*c));
    c->active = 1; c->state = CAR_ARRIVING; c->slot = target;
    c->x = ENTRY_X; c->z = SPAWN_Z; c->h = 180.0f;
    pickColor(c);
    c->nwp = buildInbound(target, c->wp);
    slotState[target] = SLOT_RESERVED;
    slotCar[target] = ci;
    slotName(target, nm);
    if (target == selSlot) setMsg("New car created -> heading to selected slot %s (%s).", nm, typeName(slotTypeOf(target)));
    else setMsg("Selected slot busy. New car sent to nearest free slot %s (%s).", nm, typeName(slotTypeOf(target)));
}

static void startLeaving(int s) {
    Car *c = &cars[slotCar[s]];
    c->nwp = buildOutbound(s, c->wp, c->rev);
    c->cur = 0;
    c->state = CAR_LEAVING;
    slotState[s] = SLOT_LEAVING;
}

/* DOWN key: remove the car at the selected slot */
static void removeCar(void) {
    char nm[8];
    slotName(selSlot, nm);
    if (slotState[selSlot] == SLOT_OCCUPIED) {
        startLeaving(selSlot);
        setMsg("Car in slot %s is leaving through the exit gate.", nm);
    } else if (slotState[selSlot] == SLOT_RESERVED) {
        setMsg("Slot %s: a car is still arriving - wait until it parks.", nm);
    } else if (slotState[selSlot] == SLOT_LEAVING) {
        setMsg("Slot %s: the car is already leaving.", nm);
    } else {
        setMsg("Slot %s is empty - select an occupied (red) slot to remove a car.", nm);
    }
}

static void toggleEmergency(void) {
    emergency = !emergency;
    evacTimer = 0.0f;
    if (emergency) setMsg("EMERGENCY! Entry closed, all cars are being evacuated.");
    else setMsg("Emergency cleared - normal operation resumed.");
}

/* another moving car directly ahead (within ~4.6 units) ? */
static int blocked(int i) {
    int j;
    Car *a = &cars[i];
    float fx = sinf(a->h * PI / 180.0f), fz = cosf(a->h * PI / 180.0f);
    for (j = 0; j < MAXCARS; j++) {
        if (j == i || !cars[j].active || cars[j].state == CAR_PARKED) continue;
        float vx = cars[j].x - a->x, vz = cars[j].z - a->z;
        float d = sqrtf(vx * vx + vz * vz);
        if (d < 0.01f || d > 4.6f) continue;
        if ((vx * fx + vz * fz) / d > 0.85f) return 1;
    }
    return 0;
}

static void updateCar(int i, float dt) {
    Car *c = &cars[i];
    Pt t;
    float dx, dz, dist, reach;
    int last;

    if (!c->active || c->state == CAR_PARKED) return;
    t = c->wp[c->cur];
    dx = t.x - c->x; dz = t.z - c->z;
    dist = sqrtf(dx * dx + dz * dz);
    last = (c->cur == c->nwp - 1);

    if (c->rev[c->cur]) { /* reversing out of a slot: no rotation */
        float step = 3.5f * dt;
        if (step > dist) step = dist;
        if (dist > 1e-4f) { c->x += dx / dist * step; c->z += dz / dist * step; }
        dx = t.x - c->x; dz = t.z - c->z;
        dist = sqrtf(dx * dx + dz * dz);
        reach = 0.05f;
    } else {
        float want = atan2f(dx, dz) * 180.0f / PI;
        float d = angDiff(c->h, want), maxT = 260.0f * dt;
        if (fabsf(d) <= maxT) c->h = want;
        else c->h += (d > 0.0f) ? maxT : -maxT;
        if (c->h > 180.0f) c->h -= 360.0f;
        if (c->h < -180.0f) c->h += 360.0f;
        if (!blocked(i)) {
            float f = 0.3f + 0.7f * fmaxf(0.0f, cosf(d * PI / 180.0f));
            float v = 7.0f * f;
            if (last && c->state == CAR_ARRIVING && dist < 3.5f) v = 3.2f;
            c->x += sinf(c->h * PI / 180.0f) * v * dt;
            c->z += cosf(c->h * PI / 180.0f) * v * dt;
        }
        dx = t.x - c->x; dz = t.z - c->z;
        dist = sqrtf(dx * dx + dz * dz);
        reach = (last && c->state == CAR_ARRIVING) ? 0.25f : 0.6f;
    }

    if (dist < reach) {
        if (c->rev[c->cur]) { c->x = t.x; c->z = t.z; }
        if (c->state == CAR_LEAVING && c->cur == 0) { /* clear of the slot */
            slotState[c->slot] = SLOT_FREE;
            slotCar[c->slot] = -1;
        }
        c->cur++;
        if (c->cur >= c->nwp) {
            if (c->state == CAR_ARRIVING) {
                char nm[8];
                c->x = slotX(c->slot); c->z = slotZ(c->slot); c->h = slotHeading(c->slot);
                c->state = CAR_PARKED;
                slotState[c->slot] = SLOT_OCCUPIED;
                slotName(c->slot, nm);
                setMsg("Car parked successfully in slot %s (%s).", nm, typeName(slotTypeOf(c->slot)));
            } else {
                c->active = 0;
            }
        }
    }
}

static void prefillCars(void) {
    int k;
    for (k = 0; k < PREFILL; k++) {
        int s, ci;
        do { s = rand() % NSLOT; } while (slotState[s] != SLOT_FREE);
        ci = freeCarIndex();
        memset(&cars[ci], 0, sizeof(Car));
        cars[ci].active = 1; cars[ci].state = CAR_PARKED; cars[ci].slot = s;
        cars[ci].x = slotX(s); cars[ci].z = slotZ(s); cars[ci].h = slotHeading(s);
        pickColor(&cars[ci]);
        slotState[s] = SLOT_OCCUPIED;
        slotCar[s] = ci;
    }
}

static void simStep(float dt) {
    int i, g;
    animTime += dt;
    if (msgTimer > 0.0f) msgTimer -= dt;

    if (emergency) { /* evacuate one parked car every 0.8 s */
        evacTimer -= dt;
        if (evacTimer <= 0.0f) {
            for (i = 0; i < NSLOT; i++)
                if (slotState[i] == SLOT_OCCUPIED) { startLeaving(i); break; }
            evacTimer = 0.8f;
        }
    }
    for (i = 0; i < MAXCARS; i++) updateCar(i, dt);

    /* barrier gates open when a moving car is close */
    for (g = 0; g < 2; g++) {
        float gx = (g == 0) ? ENTRY_X : EXIT_X, target = 0.0f;
        for (i = 0; i < MAXCARS; i++) {
            if (!cars[i].active || cars[i].state == CAR_PARKED) continue;
            float dx = cars[i].x - gx, dz = cars[i].z - GATE_Z;
            if (dx * dx + dz * dz < 8.0f * 8.0f) target = 80.0f;
        }
        if (gateAng[g] < target) { gateAng[g] += 150.0f * dt; if (gateAng[g] > target) gateAng[g] = target; }
        if (gateAng[g] > target) { gateAng[g] -= 150.0f * dt; if (gateAng[g] < target) gateAng[g] = target; }
    }
}

/* ============================ drawing primitives ========================== */
static void col(float r, float g, float b) { glColor3f(r, g, b); }

static void box(float cx, float cy, float cz, float sx, float sy, float sz) {
    glPushMatrix();
    glTranslatef(cx, cy, cz);
    glScalef(sx, sy, sz);
    glutSolidCube(1.0f);
    glPopMatrix();
}

static void quadY(float x0, float z0, float x1, float z1, float y) {
    glNormal3f(0, 1, 0);
    glBegin(GL_QUADS);
    glVertex3f(x0, y, z0); glVertex3f(x0, y, z1);
    glVertex3f(x1, y, z1); glVertex3f(x1, y, z0);
    glEnd();
}

/* sign board with stroke text on both faces */
static void signBoard(float cx, float cy, float cz, float w, float h, float br, float bg, float bb,
                      const char *txt, float tr, float tg, float tb, int posts) {
    const char *p;
    float len = 0.0f, sc;
    for (p = txt; *p; p++) len += glutStrokeWidth(GLUT_STROKE_ROMAN, *p);
    sc = fminf(w * 0.85f / len, h * 0.60f / 119.0f);

    glEnable(GL_LIGHTING);
    col(br, bg, bb);
    box(cx, cy, cz, w, h, 0.15f);
    if (posts) {
        col(0.25f, 0.25f, 0.28f);
        box(cx - w / 2 + 0.2f, cy / 2, cz, 0.2f, cy, 0.2f);
        box(cx + w / 2 - 0.2f, cy / 2, cz, 0.2f, cy, 0.2f);
    }
    glDisable(GL_LIGHTING);
    glLineWidth(2.0f);
    col(tr, tg, tb);
    glPushMatrix();
    glTranslatef(cx - len * sc / 2, cy - 52.0f * sc, cz + 0.1f);
    glScalef(sc, sc, sc);
    for (p = txt; *p; p++) glutStrokeCharacter(GLUT_STROKE_ROMAN, *p);
    glPopMatrix();
    glPushMatrix();
    glTranslatef(cx + len * sc / 2, cy - 52.0f * sc, cz - 0.1f);
    glRotatef(180.0f, 0, 1, 0);
    glScalef(sc, sc, sc);
    for (p = txt; *p; p++) glutStrokeCharacter(GLUT_STROKE_ROMAN, *p);
    glPopMatrix();
    glEnable(GL_LIGHTING);
}

static void drawTree(float x, float z, float s) {
    glPushMatrix();
    glTranslatef(x, 0, z);
    glScalef(s, s, s);
    col(0.25f, 0.15f, 0.08f);
    box(0, 0.8f, 0, 0.35f, 1.6f, 0.35f);
    col(0.06f, 0.28f, 0.11f);
    glPushMatrix(); glTranslatef(0, 1.3f, 0); glRotatef(-90, 1, 0, 0); glutSolidCone(1.5, 3.0, 10, 2); glPopMatrix();
    col(0.08f, 0.34f, 0.14f);
    glPushMatrix(); glTranslatef(0, 2.7f, 0); glRotatef(-90, 1, 0, 0); glutSolidCone(1.1, 2.4, 10, 2); glPopMatrix();
    glPopMatrix();
}

static void drawGate(float gx, float ang, const char *label, float br, float bg, float bb) {
    int i;
    col(0.35f, 0.35f, 0.38f);
    box(gx - 2.9f, 1.6f, GATE_Z, 0.8f, 3.2f, 0.8f);
    box(gx + 2.9f, 1.6f, GATE_Z, 0.8f, 3.2f, 0.8f);
    signBoard(gx, 3.6f, GATE_Z, 6.6f, 1.0f, br, bg, bb, label, 1.0f, 1.0f, 1.0f, 0);
    col(0.2f, 0.2f, 0.22f);
    box(gx - 2.5f, 0.5f, GATE_Z + 0.7f, 0.35f, 1.0f, 0.35f);
    glPushMatrix(); /* barrier arm */
    glTranslatef(gx - 2.5f, 1.0f, GATE_Z + 0.7f);
    glRotatef(ang, 0, 0, 1);
    for (i = 0; i < 5; i++) {
        if (i % 2 == 0) col(0.9f, 0.1f, 0.1f); else col(0.95f, 0.95f, 0.95f);
        box(i + 0.5f, 0, 0, 1.0f, 0.14f, 0.14f);
    }
    glPopMatrix();
}

static const float POLES[][2] = {{-20.8f, -14.0f}, {-7.0f, -14.2f}, {7.0f, -14.2f}, {20.8f, -14.0f},
                                 {-20.8f, -5.5f},  {-20.8f, 5.5f},  {-5.0f, 13.6f}, {5.0f, 13.6f},
                                 {13.0f, 13.6f},   {-12.0f, 19.5f}};
#define NPOLES (int)(sizeof(POLES) / sizeof(POLES[0]))

static void drawEnvironment(void) {
    int i;
    float x, z;
    glNormal3f(0, 1, 0);
    col(0.03f, 0.07f, 0.04f); quadY(-70, -70, 70, 70, -0.08f);        /* grass     */
    col(0.11f, 0.11f, 0.13f); quadY(-22, -15, 22, 14, 0.0f);           /* lot       */
    quadY(ENTRY_X - 2.5f, 13, ENTRY_X + 2.5f, 26, 0.0f);              /* entry rd  */
    quadY(EXIT_X - 2.5f, 13, EXIT_X + 2.5f, 26, 0.0f);                /* exit rd   */
    col(0.16f, 0.16f, 0.18f);                                          /* aisles    */
    quadY(-22, -8, 22, -3, 0.012f);
    quadY(-22, 8, 22, 13, 0.012f);
    quadY(16, -8, 22, 13, 0.012f);
    quadY(ENTRY_X - 2.5f, 13, ENTRY_X + 2.5f, 26, 0.012f);
    quadY(EXIT_X - 2.5f, 13, EXIT_X + 2.5f, 26, 0.012f);

    /* dashed centre lines */
    glDisable(GL_LIGHTING);
    col(0.85f, 0.7f, 0.1f);
    for (x = -21.0f; x < 15.0f; x += 2.4f) {
        quadY(x, -5.30f, x + 1.2f, -5.20f, 0.03f);
        quadY(x, 10.45f, x + 1.2f, 10.55f, 0.03f);
    }
    for (z = -7.0f; z < 12.0f; z += 2.4f) quadY(18.45f, z, 18.55f, z + 1.2f, 0.03f);
    glEnable(GL_LIGHTING);

    /* perimeter walls */
    col(0.28f, 0.28f, 0.32f);
    box(0, 0.5f, -15.3f, 45.2f, 1.0f, 0.6f);
    box(-22.3f, 0.5f, -0.5f, 0.6f, 1.0f, 30.0f);
    box(22.3f, 0.5f, -0.5f, 0.6f, 1.0f, 30.0f);
    box(-18.55f, 0.5f, 14.3f, 8.1f, 1.0f, 0.6f);
    box(3.5f, 0.5f, 14.3f, 26.0f, 1.0f, 0.6f);

    /* trees */
    for (x = -24.0f; x <= 24.0f; x += 8.0f) drawTree(x, -19.0f, 1.0f + 0.15f * ((int)x % 3));
    for (z = -12.0f; z <= 12.0f; z += 8.0f) { drawTree(-26.0f, z, 1.1f); drawTree(26.0f, z, 1.0f); }
    drawTree(-20.0f, 17.0f, 1.0f); drawTree(-4.0f, 18.0f, 1.2f);
    drawTree(5.0f, 17.5f, 1.0f);   drawTree(12.0f, 18.0f, 1.1f);

    /* lamp posts */
    for (i = 0; i < NPOLES; i++) {
        glPushMatrix();
        glTranslatef(POLES[i][0], 0, POLES[i][1]);
        col(0.2f, 0.2f, 0.22f);
        glPushMatrix(); glRotatef(-90, 1, 0, 0); gluCylinder(quad, 0.12, 0.09, 5.0, 8, 1); glPopMatrix();
        glDisable(GL_LIGHTING);
        col(1.0f, 0.92f, 0.65f);
        glTranslatef(0, 5.1f, 0);
        glutSolidSphere(0.3, 10, 8);
        glEnable(GL_LIGHTING);
        glPopMatrix();
    }

    /* gates and zone signs */
    drawGate(ENTRY_X, gateAng[0], "ENTRY", 0.05f, 0.15f, 0.55f);
    drawGate(EXIT_X, gateAng[1], "EXIT", 0.55f, 0.12f, 0.08f);
    signBoard(-12.0f, 3.6f, 2.5f, 7.2f, 1.1f, 0.65f, 0.50f, 0.05f, "ACCESSIBLE", 1, 1, 1, 1);
    signBoard(-4.0f, 3.6f, 2.5f, 7.2f, 1.1f, 0.12f, 0.45f, 0.15f, "STANDARD", 1, 1, 1, 1);
    signBoard(8.0f, 3.6f, 2.5f, 14.4f, 1.1f, 0.10f, 0.30f, 0.75f, "EV CHARGING", 1, 1, 1, 1);
    signBoard(0.0f, 3.2f, -14.2f, 12.0f, 1.0f, 0.12f, 0.45f, 0.15f, "STANDARD PARKING", 1, 1, 1, 0);
}

/* parking slots: coloured pad + zone border */
static void drawSlots(void) {
    int s;
    glDisable(GL_LIGHTING);
    for (s = 0; s < NSLOT; s++) {
        float x = slotX(s), z = slotZ(s), hw = SLOT_W / 2 - 0.1f, hl = SLOT_L / 2 - 0.1f;
        float r, g, b, bR, bG, bB;
        int t = slotTypeOf(s);

        switch (slotState[s]) {
        case SLOT_OCCUPIED: r = 0.62f; g = 0.08f; b = 0.08f; break;
        case SLOT_RESERVED:
        case SLOT_LEAVING: {
            float k = 0.6f + 0.4f * sinf(animTime * 8.0f);
            r = 0.95f * k; g = 0.50f * k; b = 0.05f; break;
        }
        default:
            if (t == T_EV) { r = 0.10f; g = 0.30f; b = 0.85f; }
            else if (t == T_ACC) { r = 0.85f; g = 0.70f; b = 0.05f; }
            else { r = 0.08f; g = 0.55f; b = 0.18f; }
        }
        if (emergency) {
            float k = (sinf(animTime * 10.0f) > 0.0f) ? 1.0f : 0.25f;
            r = 0.9f * k; g = 0.05f; b = 0.05f;
        }
        glColor3f(r, g, b);
        quadY(x - hw, z - hl, x + hw, z + hl, 0.03f);

        if (t == T_EV) { bR = 0.3f; bG = 0.7f; bB = 1.0f; }
        else if (t == T_ACC) { bR = 1.0f; bG = 0.9f; bB = 0.2f; }
        else { bR = 0.9f; bG = 0.9f; bB = 0.9f; }
        glColor3f(bR, bG, bB);
        glLineWidth(2.0f);
        glBegin(GL_LINE_LOOP);
        glVertex3f(x - hw - 0.05f, 0.06f, z - hl - 0.05f);
        glVertex3f(x + hw + 0.05f, 0.06f, z - hl - 0.05f);
        glVertex3f(x + hw + 0.05f, 0.06f, z + hl + 0.05f);
        glVertex3f(x - hw - 0.05f, 0.06f, z + hl + 0.05f);
        glEnd();
    }
    glEnable(GL_LIGHTING);
}

static void drawCar(const Car *c) {
    int sx, sz;
    glPushMatrix();
    glTranslatef(c->x, 0.0f, c->z);
    glRotatef(c->h, 0, 1, 0);
    col(c->r, c->g, c->b);
    box(0, 0.55f, 0, 1.8f, 0.6f, 4.0f);              /* body            */
    box(0, 0.95f, 0.9f, 1.7f, 0.2f, 1.3f);           /* bonnet shoulder */
    col(0.08f, 0.12f, 0.18f);
    box(0, 1.15f, -0.25f, 1.62f, 0.5f, 2.0f);        /* glass cabin     */
    col(c->r * 0.85f, c->g * 0.85f, c->b * 0.85f);
    box(0, 1.42f, -0.25f, 1.55f, 0.07f, 1.8f);       /* roof            */
    col(0.04f, 0.04f, 0.04f);
    for (sx = -1; sx <= 1; sx += 2)
        for (sz = -1; sz <= 1; sz += 2) box(sx * 0.95f, 0.35f, sz * 1.3f, 0.25f, 0.7f, 0.7f);
    glDisable(GL_LIGHTING);
    col(1.0f, 0.95f, 0.7f);
    box(-0.6f, 0.65f, 2.0f, 0.4f, 0.18f, 0.06f);
    box(0.6f, 0.65f, 2.0f, 0.4f, 0.18f, 0.06f);
    col(0.9f, 0.05f, 0.05f);
    box(-0.6f, 0.65f, -2.0f, 0.4f, 0.18f, 0.06f);
    box(0.6f, 0.65f, -2.0f, 0.4f, 0.18f, 0.06f);
    glEnable(GL_LIGHTING);
    glPopMatrix();
}

/* transparent / additive effects: lamp pools, headlight cones, selector */
static void drawEffects(void) {
    int i;
    glDisable(GL_LIGHTING);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE);
    glDepthMask(GL_FALSE);

    for (i = 0; i < NPOLES; i++) {
        glPushMatrix();
        glTranslatef(POLES[i][0], 0.08f, POLES[i][1]);
        glRotatef(-90, 1, 0, 0);
        glColor4f(1.0f, 0.85f, 0.45f, 0.10f);
        gluDisk(quad, 0.0, 5.5, 24, 1);
        glColor4f(1.0f, 0.85f, 0.45f, 0.10f);
        gluDisk(quad, 0.0, 2.8, 24, 1);
        glPopMatrix();
    }
    for (i = 0; i < MAXCARS; i++) { /* headlight beams of moving cars */
        if (!cars[i].active || cars[i].state == CAR_PARKED) continue;
        if (cars[i].state == CAR_LEAVING && cars[i].cur == 0) continue;
        glPushMatrix();
        glTranslatef(cars[i].x, 0.1f, cars[i].z);
        glRotatef(cars[i].h, 0, 1, 0);
        glBegin(GL_TRIANGLES);
        glColor4f(1.0f, 0.95f, 0.7f, 0.22f); glVertex3f(0, 0, 2.0f);
        glColor4f(1.0f, 0.95f, 0.7f, 0.0f);  glVertex3f(-2.4f, 0, 9.0f);
        glColor4f(1.0f, 0.95f, 0.7f, 0.0f);  glVertex3f(2.4f, 0, 9.0f);
        glEnd();
        glPopMatrix();
    }
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_TRUE);
    glDisable(GL_BLEND);
    glEnable(GL_LIGHTING);
}

static void drawGuidance(void) {
    int tgt, i, n, k;
    Pt p[MAXWP];
    unsigned short pat;
    if (emergency) return;
    tgt = (slotState[selSlot] == SLOT_FREE) ? selSlot : nearestFreeSlot();
    if (tgt < 0) return;

    n = buildInbound(tgt, p);
    k = (int)(animTime * 12.0f) % 16;
    pat = (unsigned short)(((0x00FFu << k) | (0x00FFu >> (16 - k))) & 0xFFFFu);

    glDisable(GL_LIGHTING);
    glEnable(GL_LINE_STIPPLE);
    glLineStipple(2, pat);
    glLineWidth(4.0f);
    col(0.2f, 1.0f, 0.3f);
    glBegin(GL_LINE_STRIP);
    glVertex3f(ENTRY_X, 0.15f, 20.0f);
    for (i = 0; i < n; i++) glVertex3f(p[i].x, 0.15f, p[i].z);
    glEnd();
    glDisable(GL_LINE_STIPPLE);

    /* bobbing green arrow above the target slot */
    glPushMatrix();
    glTranslatef(slotX(tgt), 3.0f + 0.3f * sinf(animTime * 4.0f), slotZ(tgt));
    glRotatef(90, 1, 0, 0);
    glutSolidCone(0.5, 1.0, 12, 1);
    glPopMatrix();
    glEnable(GL_LIGHTING);
}

static void drawSelector(void) {
    int s = selSlot;
    float x = slotX(s), z = slotZ(s), hw = SLOT_W / 2 + 0.15f, hl = SLOT_L / 2 + 0.15f;
    float pulse = 0.6f + 0.4f * sinf(animTime * 5.0f);

    glDisable(GL_LIGHTING);
    glLineWidth(3.5f);
    glColor3f(0.2f * pulse + 0.1f, pulse, pulse);
    glBegin(GL_LINE_LOOP);
    glVertex3f(x - hw, 0.12f, z - hl); glVertex3f(x + hw, 0.12f, z - hl);
    glVertex3f(x + hw, 0.12f, z + hl); glVertex3f(x - hw, 0.12f, z + hl);
    glEnd();

    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_FALSE);
    glColor4f(0.2f, 1.0f, 1.0f, 0.08f + 0.06f * pulse);
    box(x, 1.2f, z, hw * 2, 2.4f, hl * 2);
    glDepthMask(GL_TRUE);
    glDisable(GL_BLEND);

    glColor3f(0.2f, 1.0f, 1.0f);
    glPushMatrix();
    glTranslatef(x, 3.7f + 0.3f * sinf(animTime * 4.0f), z);
    glRotatef(90, 1, 0, 0);
    glutSolidCone(0.45, 0.9, 12, 1);
    glPopMatrix();
    glEnable(GL_LIGHTING);
}

/* ================================ HUD ===================================== */
static void hudBegin(void) {
    glMatrixMode(GL_PROJECTION);
    glPushMatrix();
    glLoadIdentity();
    gluOrtho2D(0, winW, 0, winH);
    glMatrixMode(GL_MODELVIEW);
    glPushMatrix();
    glLoadIdentity();
    glDisable(GL_LIGHTING);
    glDisable(GL_DEPTH_TEST);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
}

static void hudEnd(void) {
    glDisable(GL_BLEND);
    glEnable(GL_DEPTH_TEST);
    glEnable(GL_LIGHTING);
    glMatrixMode(GL_PROJECTION);
    glPopMatrix();
    glMatrixMode(GL_MODELVIEW);
    glPopMatrix();
}

/* coordinates below are measured from the TOP-LEFT of the window */
static void hudText(float x, float y, void *font, const char *s) {
    glRasterPos2f(x, winH - y);
    for (; *s; s++) glutBitmapCharacter(font, *s);
}

static void hudPanel(float x, float y, float w, float h) {
    glColor4f(0.03f, 0.05f, 0.09f, 0.78f);
    glBegin(GL_QUADS);
    glVertex2f(x, winH - y); glVertex2f(x + w, winH - y);
    glVertex2f(x + w, winH - y - h); glVertex2f(x, winH - y - h);
    glEnd();
    glColor4f(0.35f, 0.45f, 0.65f, 0.9f);
    glLineWidth(1.5f);
    glBegin(GL_LINE_LOOP);
    glVertex2f(x, winH - y); glVertex2f(x + w, winH - y);
    glVertex2f(x + w, winH - y - h); glVertex2f(x, winH - y - h);
    glEnd();
}

static void hudSwatch(float x, float y, float r, float g, float b) {
    glColor3f(r, g, b);
    glBegin(GL_QUADS);
    glVertex2f(x, winH - y); glVertex2f(x + 18, winH - y);
    glVertex2f(x + 18, winH - y - 18); glVertex2f(x, winH - y - 18);
    glEnd();
}

static void hudRow(float x, float y, const char *label, const char *value) {
    glColor3f(0.85f, 0.88f, 0.95f);
    hudText(x, y, GLUT_BITMAP_HELVETICA_18, label);
    glColor3f(1.0f, 1.0f, 1.0f);
    hudText(x + 200, y, GLUT_BITMAP_HELVETICA_18, value);
}

static void drawHUD(void) {
    int s, i, nFree = 0, nRes = 0, nOcc = 0, nLeav = 0, evFree = 0, evTot = 0, accFree = 0, accTot = 0;
    int moving = 0;
    char buf[96], nm[8];
    float x, y;

    for (s = 0; s < NSLOT; s++) {
        int t = slotTypeOf(s);
        if (slotState[s] == SLOT_FREE) nFree++;
        else if (slotState[s] == SLOT_RESERVED) nRes++;
        else if (slotState[s] == SLOT_OCCUPIED) nOcc++;
        else nLeav++;
        if (t == T_EV) { evTot++; if (slotState[s] == SLOT_FREE) evFree++; }
        if (t == T_ACC) { accTot++; if (slotState[s] == SLOT_FREE) accFree++; }
    }
    for (i = 0; i < MAXCARS; i++)
        if (cars[i].active && cars[i].state != CAR_PARKED) moving++;

    hudBegin();

    /* ---- status panel (top-left) ---- */
    hudPanel(16, 16, 330, 318);
    glColor3f(1, 1, 1);
    hudText(32, 46, GLUT_BITMAP_TIMES_ROMAN_24, "NaviPark");
    glColor3f(0.75f, 0.85f, 1.0f);
    hudText(32, 66, GLUT_BITMAP_HELVETICA_12, "3D Smart Parking System (C / OpenGL)");
    y = 96;
    sprintf(buf, "%d", NSLOT);                       hudRow(32, y, "Total Slots", buf);   y += 24;
    sprintf(buf, "%d", nFree);                       hudRow(32, y, "Available", buf);     y += 24;
    sprintf(buf, "%d", nOcc);                        hudRow(32, y, "Occupied", buf);      y += 24;
    sprintf(buf, "%d  (%d moving)", nRes + nLeav, moving); hudRow(32, y, "Reserved / Busy", buf); y += 24;
    sprintf(buf, "%d / %d free", evFree, evTot);     hudRow(32, y, "EV Slots", buf);      y += 24;
    sprintf(buf, "%d / %d free", accFree, accTot);   hudRow(32, y, "Accessible", buf);    y += 24;
    sprintf(buf, "%d %%", (nOcc * 100) / NSLOT);     hudRow(32, y, "Occupancy", buf);     y += 30;

    slotName(selSlot, nm);
    {
        const char *st = slotState[selSlot] == SLOT_FREE ? "FREE" :
                         slotState[selSlot] == SLOT_OCCUPIED ? "OCCUPIED" :
                         slotState[selSlot] == SLOT_RESERVED ? "CAR ARRIVING" : "CAR LEAVING";
        glColor3f(0.3f, 1.0f, 1.0f);
        sprintf(buf, "Selected: %s  [%s]  - %s", nm, typeName(slotTypeOf(selSlot)), st);
        hudText(32, y, GLUT_BITMAP_HELVETICA_18, buf);
    }

    /* ---- legend (top-right) ---- */
    x = winW - 16 - 235;
    hudPanel(x, 16, 235, 236);
    y = 44;
    hudSwatch(x + 14, y - 14, 0.08f, 0.55f, 0.18f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "Available Slot"); y += 28;
    hudSwatch(x + 14, y - 14, 0.62f, 0.08f, 0.08f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "Occupied Slot"); y += 28;
    hudSwatch(x + 14, y - 14, 0.10f, 0.30f, 0.85f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "EV Charging Slot"); y += 28;
    hudSwatch(x + 14, y - 14, 0.85f, 0.70f, 0.05f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "Accessible Slot"); y += 28;
    hudSwatch(x + 14, y - 14, 0.95f, 0.50f, 0.05f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "Car Arriving/Leaving"); y += 28;
    hudSwatch(x + 14, y - 14, 0.20f, 1.00f, 1.00f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "Selected Slot"); y += 28;
    hudSwatch(x + 14, y - 14, 0.20f, 1.00f, 0.30f); glColor3f(1, 1, 1); hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, "Navigation Path");

    /* ---- controls (bottom-left) ---- */
    hudPanel(16, winH - 16 - 196, 372, 196);
    y = winH - 16 - 196 + 26;
    glColor3f(1, 1, 1); hudText(30, y, GLUT_BITMAP_HELVETICA_18, "Controls"); y += 24;
    glColor3f(0.85f, 0.9f, 1.0f);
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "LEFT / RIGHT      : select parking slot"); y += 18;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "UP                      : create car & park it"); y += 18;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "DOWN                : remove car from selected slot"); y += 18;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "PAGE UP / DOWN : jump to previous / next row"); y += 18;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "Mouse drag / wheel : orbit / zoom camera"); y += 18;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "R : reset camera    E : emergency    P : screenshot"); y += 18;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "ESC : exit");

    /* ---- message bar (bottom-centre) ---- */
    if (msgTimer > 0.0f) {
        float w = (float)glutBitmapLength(GLUT_BITMAP_HELVETICA_18, (const unsigned char *)msg);
        hudPanel((winW - w) / 2 - 16, winH - 16 - 40, w + 32, 40);
        glColor3f(1.0f, 0.95f, 0.6f);
        hudText((winW - w) / 2, winH - 16 - 14, GLUT_BITMAP_HELVETICA_18, msg);
    }

    /* ---- emergency banner (top-centre) ---- */
    if (emergency && sinf(animTime * 8.0f) > -0.3f) {
        const char *t = "EMERGENCY EVACUATION ACTIVE";
        float w = (float)glutBitmapLength(GLUT_BITMAP_TIMES_ROMAN_24, (const unsigned char *)t);
        glColor4f(0.7f, 0.0f, 0.0f, 0.85f);
        glBegin(GL_QUADS);
        glVertex2f((winW - w) / 2 - 20, winH - 16); glVertex2f((winW + w) / 2 + 20, winH - 16);
        glVertex2f((winW + w) / 2 + 20, winH - 62); glVertex2f((winW - w) / 2 - 20, winH - 62);
        glEnd();
        glColor3f(1, 1, 1);
        hudText((winW - w) / 2, 48, GLUT_BITMAP_TIMES_ROMAN_24, t);
    }
    hudEnd();
}

/* ============================== callbacks ================================= */
static void display(void) {
    int i;
    float yaw = camYaw * PI / 180.0f, pit = camPitch * PI / 180.0f;
    float tx = -2.5f, ty = 0.0f, tz = 3.5f;
    GLfloat moon[] = {-0.3f, 1.0f, 0.5f, 0.0f};
    GLfloat warm[] = {0.0f, 14.0f, 2.0f, 1.0f};

    glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
    glMatrixMode(GL_MODELVIEW);
    glLoadIdentity();
    gluLookAt(tx + camR * cosf(pit) * sinf(yaw), ty + camR * sinf(pit), tz + camR * cosf(pit) * cosf(yaw),
              tx, ty, tz, 0, 1, 0);
    glLightfv(GL_LIGHT0, GL_POSITION, moon);
    glLightfv(GL_LIGHT1, GL_POSITION, warm);

    drawEnvironment();
    drawSlots();
    for (i = 0; i < MAXCARS; i++)
        if (cars[i].active) drawCar(&cars[i]);
    drawGuidance();
    drawSelector();
    drawEffects();
    drawHUD();

    glutSwapBuffers();
}

static void reshape(int w, int h) {
    if (h < 1) h = 1;
    winW = (float)w; winH = (float)h;
    glViewport(0, 0, w, h);
    glMatrixMode(GL_PROJECTION);
    glLoadIdentity();
    gluPerspective(45.0, (double)w / (double)h, 1.0, 300.0);
    glMatrixMode(GL_MODELVIEW);
}

static void special(int key, int x, int y) {
    (void)x; (void)y;
    switch (key) {
    case GLUT_KEY_LEFT:      selSlot = (selSlot + NSLOT - 1) % NSLOT; break;
    case GLUT_KEY_RIGHT:     selSlot = (selSlot + 1) % NSLOT; break;
    case GLUT_KEY_PAGE_UP:   selSlot = (selSlot + NSLOT - COLS) % NSLOT; break;
    case GLUT_KEY_PAGE_DOWN: selSlot = (selSlot + COLS) % NSLOT; break;
    case GLUT_KEY_UP:        parkNewCar(); break;
    case GLUT_KEY_DOWN:      removeCar(); break;
    default: break;
    }
    glutPostRedisplay();
}

static void saveScreenshot(void) {
    int w = (int)winW, h = (int)winH, y;
    unsigned char *px = (unsigned char *)malloc((size_t)w * h * 3);
    FILE *f;
    if (!px) return;
    glPixelStorei(GL_PACK_ALIGNMENT, 1);
    glReadPixels(0, 0, w, h, GL_RGB, GL_UNSIGNED_BYTE, px);
    f = fopen("navipark_screenshot.ppm", "wb");
    if (f) {
        fprintf(f, "P6\n%d %d\n255\n", w, h);
        for (y = h - 1; y >= 0; y--) fwrite(px + (size_t)y * w * 3, 1, (size_t)w * 3, f);
        fclose(f);
        setMsg("Screenshot saved to navipark_screenshot.ppm");
    }
    free(px);
}

static void keyboard(unsigned char key, int x, int y) {
    (void)x; (void)y;
    if (key == 27) exit(0);
    else if (key == 'r' || key == 'R') { camYaw = -12.0f; camPitch = 48.0f; camR = 56.0f; }
    else if (key == 'e' || key == 'E') toggleEmergency();
    else if (key == 'p' || key == 'P') saveScreenshot();
    glutPostRedisplay();
}

static void mouse(int button, int state, int x, int y) {
    if (button == GLUT_LEFT_BUTTON) {
        dragging = (state == GLUT_DOWN);
        lastMX = x; lastMY = y;
    }
}

static void motion(int x, int y) {
    if (!dragging) return;
    camYaw -= (x - lastMX) * 0.4f;
    camPitch += (y - lastMY) * 0.4f;
    if (camPitch > 89.0f) camPitch = 89.0f;
    if (camPitch < 8.0f) camPitch = 8.0f;
    lastMX = x; lastMY = y;
    glutPostRedisplay();
}

static void wheel(int wheelNo, int dir, int x, int y) {
    (void)wheelNo; (void)x; (void)y;
    camR -= dir * 2.5f;
    if (camR < 15.0f) camR = 15.0f;
    if (camR > 130.0f) camR = 130.0f;
    glutPostRedisplay();
}

static void tick(int v) {
    static int last = 0;
    int now = glutGet(GLUT_ELAPSED_TIME);
    float dt = (last == 0) ? 0.016f : (now - last) / 1000.0f;
    (void)v;
    last = now;
    if (dt > 0.1f) dt = 0.1f;
    simStep(dt);
    glutPostRedisplay();
    glutTimerFunc(16, tick, 0);
}

static void initApp(void) {
    int s;
    GLfloat moonA[] = {0.20f, 0.22f, 0.30f, 1.0f}, moonD[] = {0.45f, 0.50f, 0.68f, 1.0f};
    GLfloat warmD[] = {0.55f, 0.45f, 0.28f, 1.0f}, black[] = {0, 0, 0, 1};
    GLfloat spec[] = {0.25f, 0.25f, 0.25f, 1.0f};

    quad = gluNewQuadric();
    glClearColor(0.02f, 0.03f, 0.07f, 1.0f);
    glEnable(GL_DEPTH_TEST);
    glEnable(GL_NORMALIZE);
    glEnable(GL_LINE_SMOOTH);
    glHint(GL_LINE_SMOOTH_HINT, GL_NICEST);
    glShadeModel(GL_SMOOTH);

    glEnable(GL_LIGHTING);
    glEnable(GL_LIGHT0);
    glLightfv(GL_LIGHT0, GL_AMBIENT, moonA);
    glLightfv(GL_LIGHT0, GL_DIFFUSE, moonD);
    glEnable(GL_LIGHT1);
    glLightfv(GL_LIGHT1, GL_AMBIENT, black);
    glLightfv(GL_LIGHT1, GL_DIFFUSE, warmD);
    glLightf(GL_LIGHT1, GL_LINEAR_ATTENUATION, 0.015f);
    glEnable(GL_COLOR_MATERIAL);
    glColorMaterial(GL_FRONT_AND_BACK, GL_AMBIENT_AND_DIFFUSE);
    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, spec);
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 30.0f);

    for (s = 0; s < NSLOT; s++) { slotState[s] = SLOT_FREE; slotCar[s] = -1; }
    srand(7);
    prefillCars();
}

int main(int argc, char **argv) {
    glutInit(&argc, argv);
    glutInitDisplayMode(GLUT_DOUBLE | GLUT_RGB | GLUT_DEPTH);
    glutInitWindowSize(1280, 800);
    glutCreateWindow("NaviPark - 3D Smart Parking System (OpenGL)");
    initApp();
    glutDisplayFunc(display);
    glutReshapeFunc(reshape);
    glutKeyboardFunc(keyboard);
    glutSpecialFunc(special);
    glutMouseFunc(mouse);
    glutMotionFunc(motion);
    glutMouseWheelFunc(wheel);
    glutTimerFunc(16, tick, 0);
    glutMainLoop();
    return 0;
}