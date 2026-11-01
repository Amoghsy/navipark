/*
 * ============================================================================
 *  NaviPark v2 - 3D Smart Parking System (C / OpenGL / freeglut)
 * ============================================================================
 *
 *  BUILD (MSYS2 UCRT64 / Windows):
 *    pacman -S mingw-w64-ucrt-x86_64-freeglut
 *    gcc navipark_v2.c -o navipark.exe -lfreeglut -lopengl32 -lglu32 -lwinmm -lm
 *
 *  BUILD (Linux, no sound):
 *    gcc navipark_v2.c -o navipark -lGL -lGLU -lglut -lm
 *
 *  CONTROLS
 *   No car being driven:
 *     LEFT / RIGHT : select a parking slot       PGUP / PGDN : jump a row
 *     UP           : create a NEW car at the entry gate and DRIVE it yourself
 *     DOWN         : remove the car parked in the selected slot (valet exit)
 *     A            : auto-valet - a new car parks itself
 *   While driving your car:
 *     UP / DOWN    : accelerate / brake and reverse
 *     LEFT / RIGHT : steer
 *     SPACE        : handbrake            H : horn
 *     T            : change target slot   C : camera (overview/follow/chase)
 *     X            : cancel / remove your car
 *     Park fully inside the lines of a FREE slot and stop - the system detects
 *     it, settles the car, plays a chime and gives you a parking score.
 *   Always: mouse drag = orbit, wheel = zoom, R reset camera, E emergency,
 *           M mute, P screenshot, ESC quit.
 * ============================================================================
 */

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <mmsystem.h>
#endif
#include <GL/freeglut.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PI 3.14159265f
#define RAD(d) ((d) * PI / 180.0f)
#define DEG(r) ((r) * 180.0f / PI)

/* =============================== SOUND ==================================== */
enum { SFX_BLIP = 0, SFX_HORN, SFX_CRASH, SFX_PARK, SFX_FAIL, SFX_GATE, SFX_WHOOSH, SFX_CHIME, SFX_COUNT };

static void sfx(int id);
static void audioSet(float engLevel, float engSpeed, int reverseBeep, int siren);
static void audioToggleMute(void);
static int audioMuted(void);
static void audioInit(void);

#ifdef _WIN32
/* Tiny software synth + mixer streamed through the Windows waveOut API.
   No audio files are needed - every sound is generated mathematically.   */
#define SR 22050
#define ABUF 1100
#define NBUF 4
typedef struct { int id, pos, len; } Voice;
static HWAVEOUT hwo;
static WAVEHDR whdr[NBUF];
static short wbuf[NBUF][ABUF];
static CRITICAL_SECTION acs;
static Voice voices[10];
static volatile float aEngLevel = 0, aEngSpeed = 0;
static volatile int aReverse = 0, aSiren = 0, aMuted = 0, aRun = 0, aOk = 0;
static HANDLE aThread;
static unsigned int rngState = 12345u;
static const float SFX_LEN[SFX_COUNT] = {0.06f, 0.50f, 0.70f, 0.90f, 0.35f, 0.90f, 0.50f, 0.35f};

static float nrand(void) {
    rngState = rngState * 1664525u + 1013904223u;
    return ((rngState >> 8) & 0xFFFF) / 32768.0f - 1.0f;
}

static float voiceSample(const Voice *v) {
    float t = (float)v->pos / SR, d = (float)v->len / SR, s = 0.0f, e;
    static const float notes[4] = {523.25f, 659.25f, 783.99f, 1046.5f};
    switch (v->id) {
    case SFX_BLIP:
        s = sinf(2 * PI * 1200.0f * t) * (1.0f - t / d) * 0.45f;
        break;
    case SFX_HORN:
        e = fminf(t / 0.015f, 1.0f) * fminf((d - t) / 0.06f, 1.0f);
        s = tanhf(1.6f * (sinf(2 * PI * 392.0f * t) + 0.8f * sinf(2 * PI * 494.0f * t))) * 0.30f * e;
        break;
    case SFX_CRASH:
        e = expf(-t * 7.0f);
        s = (nrand() * 0.7f + sinf(2 * PI * (90.0f - 40.0f * t) * t) * 0.9f) * e * 0.9f;
        break;
    case SFX_PARK: {
        int n = (int)(t / 0.13f);
        float tt;
        if (n > 3) n = 3;
        tt = t - n * 0.13f;
        e = expf(-tt * 5.0f) * fminf(tt / 0.005f, 1.0f);
        s = (sinf(2 * PI * notes[n] * t) + 0.3f * sinf(4 * PI * notes[n] * t)) * e * 0.40f;
        break;
    }
    case SFX_FAIL:
        e = 1.0f - t / d;
        s = (sinf(2 * PI * (300.0f - 120.0f * t / d) * t) > 0 ? 1.0f : -1.0f) * 0.14f * e;
        break;
    case SFX_GATE: {
        float f = 70.0f + 40.0f * (t / d), ph = f * t;
        e = fminf(t / 0.05f, 1.0f) * fminf((d - t) / 0.15f, 1.0f);
        s = ((ph - floorf(ph)) * 2.0f - 1.0f) * 0.22f * e + nrand() * 0.05f * e;
        break;
    }
    case SFX_WHOOSH:
        e = sinf(PI * t / d);
        s = (nrand() * 0.25f + sinf(2 * PI * (200.0f + 500.0f * t) * t) * 0.15f) * e;
        break;
    case SFX_CHIME: {
        int n = (t < 0.15f) ? 0 : 1;
        e = expf(-(t - n * 0.15f) * 8.0f);
        s = sinf(2 * PI * (n ? 880.0f : 660.0f) * t) * e * 0.38f;
        break;
    }
    default: break;
    }
    return s;
}

static void fillBuffer(short *out) {
    static float ph = 0, lvl = 0, spd = 0, beepT = 0, sirT = 0, sph = 0, sirLvl = 0, rumble = 0;
    int i, k;
    EnterCriticalSection(&acs);
    for (i = 0; i < ABUF; i++) {
        float s, f, eng;
        lvl += (aEngLevel - lvl) * 0.0008f;
        spd += (aEngSpeed - spd) * 0.0008f;
        f = 34.0f + 75.0f * spd;
        ph += 2 * PI * f / SR;
        if (ph > 2 * PI) ph -= 2 * PI;
        eng = 0.6f * sinf(ph) + 0.35f * sinf(2 * ph) + 0.25f * sinf(3 * ph) + 0.15f * sinf(5 * ph);
        rumble += (nrand() - rumble) * 0.05f;
        s = lvl * (0.20f * eng + 0.10f * rumble * (0.4f + spd));
        if (aReverse) {
            beepT += 1.0f / SR;
            if (beepT > 0.8f) beepT -= 0.8f;
            if (beepT < 0.3f) s += 0.10f * sinf(2 * PI * 1000.0f * beepT);
        } else beepT = 0.0f;
        sirLvl += ((aSiren ? 1.0f : 0.0f) - sirLvl) * 0.001f;
        if (sirLvl > 0.001f) {
            sirT += 1.0f / SR;
            sph += 2 * PI * (700.0f + 250.0f * sinf(2 * PI * 0.6f * sirT)) / SR;
            s += 0.10f * sirLvl * tanhf(2.0f * sinf(sph));
        }
        for (k = 0; k < 10; k++) {
            if (voices[k].len > 0 && voices[k].pos < voices[k].len) {
                s += voiceSample(&voices[k]);
                voices[k].pos++;
            }
        }
        if (aMuted) s = 0.0f;
        s *= 0.85f;
        if (s > 1.0f) s = 1.0f;
        if (s < -1.0f) s = -1.0f;
        out[i] = (short)(s * 22000.0f);
    }
    LeaveCriticalSection(&acs);
}

static DWORD WINAPI audioThread(LPVOID p) {
    (void)p;
    while (aRun) {
        int i;
        for (i = 0; i < NBUF; i++) {
            if (whdr[i].dwFlags & WHDR_DONE) {
                fillBuffer(wbuf[i]);
                waveOutWrite(hwo, &whdr[i], sizeof(WAVEHDR));
            }
        }
        Sleep(3);
    }
    return 0;
}

static void audioShutdown(void) {
    int i;
    if (!aOk) return;
    aRun = 0;
    WaitForSingleObject(aThread, 300);
    waveOutReset(hwo);
    for (i = 0; i < NBUF; i++) waveOutUnprepareHeader(hwo, &whdr[i], sizeof(WAVEHDR));
    waveOutClose(hwo);
    aOk = 0;
}

static void audioInit(void) {
    WAVEFORMATEX wf;
    int i;
    memset(&wf, 0, sizeof(wf));
    wf.wFormatTag = WAVE_FORMAT_PCM;
    wf.nChannels = 1;
    wf.nSamplesPerSec = SR;
    wf.wBitsPerSample = 16;
    wf.nBlockAlign = 2;
    wf.nAvgBytesPerSec = SR * 2;
    if (waveOutOpen(&hwo, WAVE_MAPPER, &wf, 0, 0, CALLBACK_NULL) != MMSYSERR_NOERROR) return;
    InitializeCriticalSection(&acs);
    memset(voices, 0, sizeof(voices));
    for (i = 0; i < NBUF; i++) {
        memset(&whdr[i], 0, sizeof(WAVEHDR));
        whdr[i].lpData = (LPSTR)wbuf[i];
        whdr[i].dwBufferLength = ABUF * 2;
        waveOutPrepareHeader(hwo, &whdr[i], sizeof(WAVEHDR));
        fillBuffer(wbuf[i]);
        waveOutWrite(hwo, &whdr[i], sizeof(WAVEHDR));
    }
    aRun = 1;
    aOk = 1;
    aThread = CreateThread(NULL, 0, audioThread, NULL, 0, NULL);
    atexit(audioShutdown);
}

static void sfx(int id) {
    int k, slot = 0, oldest = -1;
    if (!aOk || id < 0 || id >= SFX_COUNT) return;
    EnterCriticalSection(&acs);
    for (k = 0; k < 10; k++) {
        if (voices[k].len == 0 || voices[k].pos >= voices[k].len) { slot = k; oldest = -2; break; }
        if (voices[k].pos > oldest) { oldest = voices[k].pos; slot = k; }
    }
    voices[slot].id = id;
    voices[slot].pos = 0;
    voices[slot].len = (int)(SFX_LEN[id] * SR);
    LeaveCriticalSection(&acs);
}

static void audioSet(float engLevel, float engSpeed, int reverseBeep, int siren) {
    aEngLevel = engLevel; aEngSpeed = engSpeed; aReverse = reverseBeep; aSiren = siren;
}
static void audioToggleMute(void) { aMuted = !aMuted; }
static int audioMuted(void) { return aMuted; }

#else /* non-Windows: silent stubs so the program still builds */
static void sfx(int id) { (void)id; }
static void audioSet(float a, float b, int c, int d) { (void)a; (void)b; (void)c; (void)d; }
static void audioToggleMute(void) {}
static int audioMuted(void) { return 1; }
static void audioInit(void) {}
#endif

/* ============================ CONFIGURATION =============================== */
#define ROWS 3
#define COLS 8
#define NSLOT (ROWS * COLS)
#define MAXCARS 64
#define MAXWP 8
#define PREFILL 8

#define SLOT_W 3.0f
#define SLOT_L 5.5f
#define SLOT_PITCH 4.0f
#define SLOT_X0 (-14.0f)

static const float ROW_Z[ROWS] = {-10.75f, -0.25f, 5.25f};

#define LANE1_IN (-6.5f)
#define LANE1_OUT (-4.0f)
#define LANE2_IN 9.5f
#define LANE2_OUT 11.5f
#define CONN_IN_X 17.5f
#define CONN_OUT_X 19.5f
#define ENTRY_X (-12.0f)
#define EXIT_X 19.5f
#define GATE_Z 17.0f
#define SPAWN_Z 22.0f

#define CAR_HW 0.88f /* collision half width  */
#define CAR_HL 1.98f /* collision half length */

enum { SLOT_FREE = 0, SLOT_RESERVED, SLOT_OCCUPIED, SLOT_LEAVING };
enum { T_STD = 0, T_EV, T_ACC };
enum { CAR_ARRIVING = 0, CAR_PARKED, CAR_LEAVING, CAR_DRIVING };

typedef struct { float x, z; } Pt;

typedef struct {
    int active, state, slot, cur, nwp, braking, reversing;
    float x, z, h, v, steer;
    float r, g, b;
    float parkTimer, scoreSnap;
    Pt wp[MAXWP];
    unsigned char rev[MAXWP];
} Car;

typedef struct { float x, y, z, vx, vy, vz, life, maxl, size, r, g, b; int kind; } Particle;
typedef struct { float x, z, age, r, g, b; int on; } Ring;

/* =============================== GLOBALS ================================== */
#define MAXPART 600
static Car cars[MAXCARS];
static int slotState[NSLOT], slotCar[NSLOT];
static int selSlot = 0, playerIdx = -1, playerTarget = -1, playerRoute = 0, playerSlotUnder = -1, playerAligned = 0;
static int emergency = 0;
static float evacTimer = 0, animTime = 0, crashCool = 0, smokeT = 0, flashAlpha = 0;
static float gateAng[2] = {0, 0}, gateTgt[2] = {0, 0};
static int keyL = 0, keyR = 0, keyU = 0, keyD = 0, keyBrake = 0;
static Particle parts[MAXPART];
static int partHead = 0;
static Ring rings[8];
static char msg[200] = "Welcome to NaviPark!  UP = new car (drive it)   A = auto-valet   DOWN = remove car";
static float msgTimer = 7.0f;
static char hint[120] = "";

static float winW = 1280, winH = 800;
static float camYaw = -12, camPitch = 48, camTX = -2.5f, camTZ = 3.5f, camRCur = 56;
static float camRMode[3] = {56, 26, 18};
static int camMode = 0, dragging = 0, lastMX = 0, lastMY = 0;
static GLUquadric *quad;

static const float CAR_COLORS[8][3] = {
    {0.80f, 0.10f, 0.10f}, {0.10f, 0.25f, 0.75f}, {0.85f, 0.85f, 0.88f}, {0.15f, 0.15f, 0.17f},
    {0.90f, 0.70f, 0.10f}, {0.55f, 0.58f, 0.62f}, {0.10f, 0.50f, 0.35f}, {0.60f, 0.20f, 0.60f}};

/* lamp posts: base x,z and lamp-head x,z (head height 5.6) */
static const float LAMP[11][4] = {
    {-21.0f, -14.3f, -18.5f, -12.5f}, {-7.0f, -14.5f, -7.0f, -12.2f}, {7.0f, -14.5f, 7.0f, -12.2f},
    {21.0f, -14.3f, 18.5f, -12.5f},   {-21.0f, -1.0f, -18.4f, -1.0f}, {-21.0f, 6.0f, -18.4f, 6.0f},
    {-6.0f, 13.7f, -6.0f, 11.3f},     {6.0f, 13.7f, 6.0f, 11.3f},     {14.0f, 13.7f, 14.0f, 11.3f},
    {-15.8f, 19.0f, -13.3f, 19.0f},   {23.6f, 19.0f, 21.2f, 19.0f}};
static const int LIT[7] = {1, 2, 4, 5, 6, 7, 8}; /* lamps that really light the scene */

/* ============================== UTILITIES ================================= */
static float rnd(float a, float b) { return a + (b - a) * ((float)rand() / (float)RAND_MAX); }
static float clampf(float v, float a, float b) { return v < a ? a : (v > b ? b : v); }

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
    if (r == 2) { if (c < 2) return T_ACC; if (c >= 4) return T_EV; }
    return T_STD;
}
static const char *typeName(int t) { return t == T_EV ? "EV" : (t == T_ACC ? "Accessible" : "Standard"); }
static void slotName(int s, char *out) { sprintf(out, "%c%d", 'A' + s / COLS, s % COLS + 1); }

static float angDiff(float a, float b) {
    float d = fmodf(b - a, 360.0f);
    if (d > 180.0f) d -= 360.0f;
    if (d < -180.0f) d += 360.0f;
    return d;
}

/* =========================== EFFECTS (particles) ========================== */
static void emitP(int kind, float x, float y, float z, float vx, float vy, float vz, float life, float size,
                  float r, float g, float b) {
    Particle *p = &parts[partHead];
    partHead = (partHead + 1) % MAXPART;
    p->x = x; p->y = y; p->z = z; p->vx = vx; p->vy = vy; p->vz = vz;
    p->life = p->maxl = life; p->size = size; p->r = r; p->g = g; p->b = b; p->kind = kind;
}

static void addRing(float x, float z, float r, float g, float b) {
    int i;
    for (i = 0; i < 8; i++)
        if (!rings[i].on) { rings[i].on = 1; rings[i].x = x; rings[i].z = z; rings[i].age = 0; rings[i].r = r; rings[i].g = g; rings[i].b = b; return; }
}

static void burst(float x, float z, int n, float r, float g, float b, float speed) {
    int i;
    for (i = 0; i < n; i++)
        emitP(0, x, 0.6f, z, rnd(-speed, speed), rnd(1.0f, speed * 1.4f), rnd(-speed, speed), rnd(0.4f, 1.0f), rnd(0.12f, 0.28f), r, g, b);
}

static void updateParticles(float dt) {
    int i;
    for (i = 0; i < MAXPART; i++) {
        Particle *p = &parts[i];
        if (p->life <= 0) continue;
        p->life -= dt;
        p->x += p->vx * dt; p->y += p->vy * dt; p->z += p->vz * dt;
        if (p->kind == 0) { p->vy -= 11.0f * dt; if (p->y < 0.05f) { p->y = 0.05f; p->vy *= -0.3f; } }
        else { p->size += dt * 0.9f; p->vx *= 0.97f; p->vz *= 0.97f; }
    }
    for (i = 0; i < 8; i++)
        if (rings[i].on) { rings[i].age += dt / 1.1f; if (rings[i].age >= 1.0f) rings[i].on = 0; }
}

/* ============================== ROUTE PLANNING ============================ */
static int buildInbound(int s, Pt *p) {
    int n = 0, r = s / COLS;
    float sx = slotX(s), sz = slotZ(s);
    p[n].x = ENTRY_X; p[n].z = LANE2_IN; n++;
    if (r == 2) { p[n].x = sx; p[n].z = LANE2_IN; n++; }
    else {
        p[n].x = CONN_IN_X; p[n].z = LANE2_IN; n++;
        p[n].x = CONN_IN_X; p[n].z = LANE1_IN; n++;
        p[n].x = sx; p[n].z = LANE1_IN; n++;
    }
    p[n].x = sx; p[n].z = sz; n++;
    return n;
}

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
    float L = 0, px = ENTRY_X, pz = SPAWN_Z;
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
        float d;
        if (slotState[s] != SLOT_FREE) continue;
        d = routeLength(s);
        if (d < bd) { bd = d; best = s; }
    }
    return best;
}

/* ============================ COLLISION / GEOMETRY ======================== */
static void carCorners(float x, float z, float h, float hw, float hl, float out[8][2]) {
    float s = sinf(RAD(h)), c = cosf(RAD(h));
    static const float LX[8] = {-1, 1, -1, 1, 0, 0, -1, 1};
    static const float LZ[8] = {-1, -1, 1, 1, 1, -1, 0, 0};
    int i;
    for (i = 0; i < 8; i++) {
        float lx = LX[i] * hw, lz = LZ[i] * hl;
        out[i][0] = x + lx * c + lz * s;
        out[i][1] = z - lx * s + lz * c;
    }
}

static int obbOverlap(float ax, float az, float ah, float bx, float bz, float bh) {
    float ca[8][2], cb[8][2], axes[4][2];
    int i, k;
    carCorners(ax, az, ah, CAR_HW, CAR_HL, ca);
    carCorners(bx, bz, bh, CAR_HW, CAR_HL, cb);
    axes[0][0] = sinf(RAD(ah)); axes[0][1] = cosf(RAD(ah));
    axes[1][0] = cosf(RAD(ah)); axes[1][1] = -sinf(RAD(ah));
    axes[2][0] = sinf(RAD(bh)); axes[2][1] = cosf(RAD(bh));
    axes[3][0] = cosf(RAD(bh)); axes[3][1] = -sinf(RAD(bh));
    for (k = 0; k < 4; k++) {
        float amin = 1e9f, amax = -1e9f, bmin = 1e9f, bmax = -1e9f;
        for (i = 0; i < 4; i++) {
            float pa = ca[i][0] * axes[k][0] + ca[i][1] * axes[k][1];
            float pb = cb[i][0] * axes[k][0] + cb[i][1] * axes[k][1];
            if (pa < amin) amin = pa;
            if (pa > amax) amax = pa;
            if (pb < bmin) bmin = pb;
            if (pb > bmax) bmax = pb;
        }
        if (amax < bmin || bmax < amin) return 0;
    }
    return 1;
}

static int inDriveable(float x, float z) {
    if (x > -21.8f && x < 21.8f && z > -14.7f && z < 13.9f) return 1;
    if (fabsf(x - ENTRY_X) < 2.4f && z >= 13.0f && z < 40.0f) return 1;
    if (fabsf(x - EXIT_X) < 2.4f && z >= 13.0f && z < 40.0f) return 1;
    return 0;
}

/* does a car placed at (x,z,h) hit a wall or another car? contact point returned */
static int collidesAt(int self, float x, float z, float h, float *cx, float *cz) {
    float pts[8][2];
    int i;
    carCorners(x, z, h, CAR_HW, CAR_HL, pts);
    for (i = 0; i < 8; i++)
        if (!inDriveable(pts[i][0], pts[i][1])) { *cx = pts[i][0]; *cz = pts[i][1]; return 1; }
    for (i = 0; i < MAXCARS; i++) {
        float dx, dz;
        if (i == self || !cars[i].active) continue;
        dx = cars[i].x - x; dz = cars[i].z - z;
        if (dx * dx + dz * dz > 25.0f) continue;
        if (obbOverlap(x, z, h, cars[i].x, cars[i].z, cars[i].h)) { *cx = (x + cars[i].x) / 2; *cz = (z + cars[i].z) / 2; return 1; }
    }
    return 0;
}

/* which slot is the car's centre over, and is the whole car inside its lines? */
static int slotUnderCar(const Car *c, int *full) {
    int s;
    *full = 0;
    for (s = 0; s < NSLOT; s++) {
        float sx = slotX(s), sz = slotZ(s);
        if (fabsf(c->x - sx) < SLOT_W / 2 && fabsf(c->z - sz) < SLOT_L / 2) {
            float pts[8][2];
            int i, ok = 1;
            carCorners(c->x, c->z, c->h, 0.9f, 2.0f, pts);
            for (i = 0; i < 4; i++)
                if (fabsf(pts[i][0] - sx) > SLOT_W / 2 - 0.08f || fabsf(pts[i][1] - sz) > SLOT_L / 2 - 0.08f) ok = 0;
            *full = ok;
            return s;
        }
    }
    return -1;
}

/* ============================== SIMULATION ================================ */
static int freeCarIndex(void) {
    int i;
    for (i = 0; i < MAXCARS; i++) if (!cars[i].active) return i;
    return -1;
}

static void pickColor(Car *c) {
    int k = rand() % 8;
    c->r = CAR_COLORS[k][0]; c->g = CAR_COLORS[k][1]; c->b = CAR_COLORS[k][2];
}

static int entryBlocked(void) {
    int i;
    for (i = 0; i < MAXCARS; i++) {
        float dx, dz;
        if (!cars[i].active || cars[i].state == CAR_PARKED) continue;
        dx = cars[i].x - ENTRY_X; dz = cars[i].z - SPAWN_Z;
        if (dx * dx + dz * dz < 6.0f * 6.0f) return 1;
    }
    return 0;
}

static void spawnPlayer(void) {
    int ci, t;
    char nm[8];
    Car *c;
    if (playerIdx >= 0) return;
    if (emergency) { setMsg("Emergency mode active - entry gate is closed."); sfx(SFX_FAIL); return; }
    if (entryBlocked()) { setMsg("Entry gate busy - wait for the previous car to move on."); sfx(SFX_FAIL); return; }
    ci = freeCarIndex();
    t = (slotState[selSlot] == SLOT_FREE) ? selSlot : nearestFreeSlot();
    if (ci < 0) return;
    if (t < 0) { setMsg("PARKING FULL - no free slot available."); sfx(SFX_FAIL); return; }
    c = &cars[ci];
    memset(c, 0, sizeof(*c));
    c->active = 1; c->state = CAR_DRIVING; c->slot = -1;
    c->x = ENTRY_X; c->z = SPAWN_Z + 0.5f; c->h = 180.0f;
    pickColor(c);
    playerIdx = ci; playerTarget = t; playerRoute = 0;
    camMode = 1;
    slotName(t, nm);
    sfx(SFX_CHIME);
    addRing(ENTRY_X, SPAWN_Z, 0.3f, 0.8f, 1.0f);
    setMsg("Your car is ready. Drive to slot %s (%s). UP/DOWN = gas/brake, LEFT/RIGHT = steer.", nm, typeName(slotTypeOf(t)));
}

static void valetPark(void) {
    char nm[8];
    int target, ci;
    Car *c;
    if (emergency) { setMsg("Emergency mode active - entry gate is closed."); sfx(SFX_FAIL); return; }
    if (entryBlocked()) { setMsg("Entry gate busy - wait for the previous car to move on."); sfx(SFX_FAIL); return; }
    ci = freeCarIndex();
    if (ci < 0) return;
    target = (slotState[selSlot] == SLOT_FREE) ? selSlot : nearestFreeSlot();
    if (target < 0) { setMsg("PARKING FULL - no free slot available."); sfx(SFX_FAIL); return; }
    c = &cars[ci];
    memset(c, 0, sizeof(*c));
    c->active = 1; c->state = CAR_ARRIVING; c->slot = target;
    c->x = ENTRY_X; c->z = SPAWN_Z; c->h = 180.0f;
    pickColor(c);
    c->nwp = buildInbound(target, c->wp);
    slotState[target] = SLOT_RESERVED;
    slotCar[target] = ci;
    slotName(target, nm);
    sfx(SFX_CHIME);
    setMsg("Auto-valet car heading to slot %s (%s).", nm, typeName(slotTypeOf(target)));
}

static void startLeaving(int s) {
    Car *c = &cars[slotCar[s]];
    c->nwp = buildOutbound(s, c->wp, c->rev);
    c->cur = 0;
    c->state = CAR_LEAVING;
    slotState[s] = SLOT_LEAVING;
}

static void removeCar(void) {
    char nm[8];
    slotName(selSlot, nm);
    if (slotState[selSlot] == SLOT_OCCUPIED) {
        startLeaving(selSlot);
        sfx(SFX_WHOOSH);
        setMsg("Car in slot %s is leaving through the exit gate.", nm);
    } else if (slotState[selSlot] == SLOT_RESERVED) { setMsg("Slot %s: a car is still arriving.", nm); sfx(SFX_FAIL); }
    else if (slotState[selSlot] == SLOT_LEAVING) { setMsg("Slot %s: the car is already leaving.", nm); sfx(SFX_FAIL); }
    else { setMsg("Slot %s is empty - select an occupied slot to remove a car.", nm); sfx(SFX_FAIL); }
}

static void removePlayerCar(const char *why) {
    if (playerIdx < 0) return;
    cars[playerIdx].active = 0;
    playerIdx = -1;
    camMode = 0;
    sfx(SFX_WHOOSH);
    setMsg("%s", why);
}

static void toggleEmergency(void) {
    emergency = !emergency;
    evacTimer = 0;
    if (emergency) setMsg("EMERGENCY! Entry closed - all parked cars are being evacuated.");
    else setMsg("Emergency cleared - normal operation resumed.");
    sfx(SFX_BLIP);
}

static int blocked(int i) {
    int j;
    Car *a = &cars[i];
    float fx = sinf(RAD(a->h)), fz = cosf(RAD(a->h));
    for (j = 0; j < MAXCARS; j++) {
        float vx, vz, d;
        if (j == i || !cars[j].active || cars[j].state == CAR_PARKED) continue;
        vx = cars[j].x - a->x; vz = cars[j].z - a->z;
        d = sqrtf(vx * vx + vz * vz);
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
    if (!c->active || c->state == CAR_PARKED || c->state == CAR_DRIVING) return;
    t = c->wp[c->cur];
    dx = t.x - c->x; dz = t.z - c->z;
    dist = sqrtf(dx * dx + dz * dz);
    last = (c->cur == c->nwp - 1);
    c->braking = 0;
    c->reversing = c->rev[c->cur];

    if (c->rev[c->cur]) {
        float step = 3.5f * dt;
        if (step > dist) step = dist;
        if (dist > 1e-4f) { c->x += dx / dist * step; c->z += dz / dist * step; }
        dx = t.x - c->x; dz = t.z - c->z;
        dist = sqrtf(dx * dx + dz * dz);
        reach = 0.05f;
    } else {
        float want = DEG(atan2f(dx, dz));
        float d = angDiff(c->h, want), maxT = 260.0f * dt;
        if (fabsf(d) <= maxT) c->h = want; else c->h += (d > 0) ? maxT : -maxT;
        if (c->h > 180.0f) c->h -= 360.0f;
        if (c->h < -180.0f) c->h += 360.0f;
        c->steer = clampf(d * 0.4f, -30.0f, 30.0f);
        if (!blocked(i)) {
            float f = 0.3f + 0.7f * fmaxf(0.0f, cosf(RAD(d)));
            float v = 7.0f * f;
            if (last && c->state == CAR_ARRIVING && dist < 3.5f) v = 3.2f;
            c->x += sinf(RAD(c->h)) * v * dt;
            c->z += cosf(RAD(c->h)) * v * dt;
        } else c->braking = 1;
        dx = t.x - c->x; dz = t.z - c->z;
        dist = sqrtf(dx * dx + dz * dz);
        reach = (last && c->state == CAR_ARRIVING) ? 0.25f : 0.6f;
    }

    if (dist < reach) {
        if (c->rev[c->cur]) { c->x = t.x; c->z = t.z; }
        if (c->state == CAR_LEAVING && c->cur == 0) { slotState[c->slot] = SLOT_FREE; slotCar[c->slot] = -1; }
        c->cur++;
        if (c->cur >= c->nwp) {
            if (c->state == CAR_ARRIVING) {
                char nm[8];
                c->x = slotX(c->slot); c->z = slotZ(c->slot); c->h = slotHeading(c->slot);
                c->state = CAR_PARKED; c->v = 0; c->steer = 0; c->braking = 0; c->reversing = 0;
                slotState[c->slot] = SLOT_OCCUPIED;
                slotName(c->slot, nm);
                setMsg("Auto-valet parked the car in slot %s.", nm);
                sfx(SFX_PARK);
                addRing(c->x, c->z, 0.2f, 1.0f, 0.4f);
            } else c->active = 0;
        }
    }
}

/* -------------------------- the car YOU drive ----------------------------- */
static void finishParking(Car *c, int s) {
    char nm[8];
    float he = fminf(fabsf(angDiff(c->h, slotHeading(s))), fabsf(angDiff(c->h, slotHeading(s) + 180.0f)));
    const char *rate;
    float score = c->scoreSnap;
    (void)he;
    c->x = slotX(s); c->z = slotZ(s);
    c->h = (fabsf(angDiff(c->h, slotHeading(s))) < 90.0f) ? slotHeading(s) : slotHeading(s) + 180.0f;
    if (c->h > 180.0f) c->h -= 360.0f;
    c->v = 0; c->steer = 0; c->braking = 0; c->reversing = 0;
    c->state = CAR_PARKED; c->slot = s;
    slotState[s] = SLOT_OCCUPIED; slotCar[s] = (int)(c - cars);
    playerIdx = -1; camMode = 0;
    slotName(s, nm);
    rate = score >= 90 ? "PERFECT" : (score >= 75 ? "GREAT" : (score >= 60 ? "GOOD" : "PARKED"));
    setMsg("%s parking in slot %s (%s)!  Score: %d / 100", rate, nm, typeName(slotTypeOf(s)), (int)score);
    sfx(SFX_PARK);
    addRing(c->x, c->z, 0.2f, 1.0f, 0.4f);
    addRing(c->x, c->z, 1.0f, 0.9f, 0.3f);
    burst(c->x, c->z, 70, 0.3f, 1.0f, 0.5f, 4.5f);
    burst(c->x, c->z, 40, 1.0f, 0.9f, 0.3f, 5.5f);
}

static void updatePlayer(float dt) {
    Car *c;
    float a = 0, tgt, rate, nh, nx, nz, cx, cz;
    int s, full, i;
    char nm[8];
    if (playerIdx < 0) return;
    c = &cars[playerIdx];
    c->braking = 0;

    if (keyU && !keyD) { if (c->v < -0.2f) { a = 16.0f; c->braking = 1; } else a = 8.5f; }
    else if (keyD && !keyU) { if (c->v > 0.2f) { a = -18.0f; c->braking = 1; } else a = -6.0f; }
    else {
        if (c->v > 0) { c->v -= 3.0f * dt; if (c->v < 0) c->v = 0; }
        else { c->v += 3.0f * dt; if (c->v > 0) c->v = 0; }
    }
    if (keyBrake) {
        float dv = 22.0f * dt;
        if (c->v > 0) { c->v -= dv; if (c->v < 0) c->v = 0; } else { c->v += dv; if (c->v > 0) c->v = 0; }
        c->braking = 1;
    }
    c->v = clampf(c->v + a * dt, -3.6f, 9.5f);
    c->reversing = (c->v < -0.15f);

    tgt = ((keyL ? 1.0f : 0.0f) - (keyR ? 1.0f : 0.0f)) * 34.0f / (1.0f + fabsf(c->v) * 0.09f);
    rate = (tgt == 0.0f) ? 150.0f : 110.0f;
    if (c->steer < tgt) { c->steer += rate * dt; if (c->steer > tgt) c->steer = tgt; }
    else if (c->steer > tgt) { c->steer -= rate * dt; if (c->steer < tgt) c->steer = tgt; }

    if (c->state == CAR_DRIVING) {
        nh = c->h + DEG(c->v / 2.6f * tanf(RAD(c->steer))) * dt;
        nx = c->x + sinf(RAD((c->h + nh) / 2)) * c->v * dt;
        nz = c->z + cosf(RAD((c->h + nh) / 2)) * c->v * dt;
        if (!collidesAt(playerIdx, c->x, c->z, c->h, &cx, &cz) && collidesAt(playerIdx, nx, nz, nh, &cx, &cz)) {
            if (fabsf(c->v) > 1.5f && crashCool <= 0) {
                sfx(SFX_CRASH);
                burst(cx, cz, 30, 1.0f, 0.7f, 0.2f, 4.0f);
                crashCool = 0.5f; flashAlpha = 0.35f;
                setMsg("CRASH! Watch the walls and other cars.");
            }
            c->v = (fabsf(c->v) > 1.5f) ? -c->v * 0.2f : 0.0f;
        } else {
            c->x = nx; c->z = nz; c->h = nh;
            if (c->h > 180.0f) c->h -= 360.0f;
            if (c->h < -180.0f) c->h += 360.0f;
        }
        /* exhaust and tyre smoke */
        smokeT -= dt;
        if (smokeT <= 0) {
            smokeT = 0.07f;
            if (keyU || fabsf(c->v) > 0.5f)
                emitP(1, c->x - sinf(RAD(c->h)) * 2.1f, 0.35f, c->z - cosf(RAD(c->h)) * 2.1f, rnd(-0.2f, 0.2f), rnd(0.4f, 0.9f), rnd(-0.2f, 0.2f), 0.9f, 0.25f, 0.55f, 0.55f, 0.6f);
            if (c->braking && fabsf(c->v) > 4.0f)
                for (i = 0; i < 3; i++)
                    emitP(1, c->x + rnd(-0.9f, 0.9f), 0.2f, c->z + rnd(-1.5f, 1.5f), rnd(-0.3f, 0.3f), 0.5f, rnd(-0.3f, 0.3f), 0.8f, 0.4f, 0.75f, 0.75f, 0.78f);
        }

        /* guidance route progress */
        {
            Pt p[MAXWP];
            int n = 0;
            if (playerTarget >= 0) n = buildInbound(playerTarget, p);
            while (playerRoute < n - 1) {
                float dx = p[playerRoute].x - c->x, dz = p[playerRoute].z - c->z;
                if (dx * dx + dz * dz < 4.5f * 4.5f) playerRoute++; else break;
            }
        }
        if (playerTarget >= 0 && slotState[playerTarget] != SLOT_FREE) { playerTarget = nearestFreeSlot(); playerRoute = 0; }

        /* parking detection */
        s = slotUnderCar(c, &full);
        playerSlotUnder = s;
        playerAligned = 0;
        hint[0] = 0;
        if (s >= 0) {
            slotName(s, nm);
            if (slotState[s] != SLOT_FREE) sprintf(hint, "Slot %s is not free", nm);
            else if (!full) sprintf(hint, "Over slot %s - move fully inside the lines", nm);
            else {
                playerAligned = 1;
                if (fabsf(c->v) < 0.35f) {
                    float he = fminf(fabsf(angDiff(c->h, slotHeading(s))), fabsf(angDiff(c->h, slotHeading(s) + 180.0f)));
                    if (c->parkTimer == 0.0f)
                        c->scoreSnap = clampf(100.0f - 14.0f * fabsf(c->x - slotX(s)) - 6.0f * fabsf(c->z - slotZ(s)) - 1.4f * he, 40.0f, 100.0f);
                    c->parkTimer += dt;
                    {
                        float k = fminf(1.0f, 3.0f * dt), want = slotHeading(s);
                        if (fabsf(angDiff(c->h, want)) > 90.0f) want += 180.0f;
                        c->x += (slotX(s) - c->x) * k; c->z += (slotZ(s) - c->z) * k;
                        c->h += angDiff(c->h, want) * k;
                    }
                    sprintf(hint, "Aligned in slot %s - hold still...", nm);
                    if (c->parkTimer > 0.9f) finishParking(c, s);
                } else { c->parkTimer = 0; sprintf(hint, "Aligned in slot %s - stop the car", nm); }
            }
        } else c->parkTimer = 0;

        /* left the facility? */
        if (c->state == CAR_DRIVING && c->z > 30.0f) {
            removePlayerCar("You left the parking facility - car removed.");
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
        slotState[s] = SLOT_OCCUPIED; slotCar[s] = ci;
    }
}

static void updateCamera(float dt) {
    float tx = -2.5f, tz = 3.5f, R, k = 1.0f - expf(-6.0f * dt);
    Car *p = (playerIdx >= 0) ? &cars[playerIdx] : NULL;
    if (!p) camMode = 0;
    R = camRMode[camMode];
    if (p && camMode > 0) { tx = p->x; tz = p->z; }
    camTX += (tx - camTX) * k; camTZ += (tz - camTZ) * k; camRCur += (R - camRCur) * k;
    if (p && camMode == 2) {
        camYaw += angDiff(camYaw, p->h + 180.0f) * k;
        camPitch += (30.0f - camPitch) * k;
    }
    if (camYaw > 180.0f) camYaw -= 360.0f;
    if (camYaw < -180.0f) camYaw += 360.0f;
}

static void simStep(float dt) {
    int i, g, anyMoving = 0, anyRev = 0;
    float engLevel = 0, engSpeed = 0;
    animTime += dt;
    if (msgTimer > 0) msgTimer -= dt;
    if (crashCool > 0) crashCool -= dt;
    if (flashAlpha > 0) { flashAlpha -= dt * 0.6f; if (flashAlpha < 0) flashAlpha = 0; }

    if (emergency) {
        evacTimer -= dt;
        if (evacTimer <= 0) {
            for (i = 0; i < NSLOT; i++) if (slotState[i] == SLOT_OCCUPIED) { startLeaving(i); break; }
            evacTimer = 0.8f;
        }
    }
    updatePlayer(dt);
    for (i = 0; i < MAXCARS; i++) {
        updateCar(i, dt);
        if (cars[i].active && (cars[i].state == CAR_ARRIVING || cars[i].state == CAR_LEAVING)) {
            anyMoving = 1;
            if (cars[i].reversing) anyRev = 1;
        }
    }
    for (g = 0; g < 2; g++) {
        float gx = (g == 0) ? ENTRY_X : EXIT_X, target = 0;
        for (i = 0; i < MAXCARS; i++) {
            float dx, dz;
            if (!cars[i].active || cars[i].state == CAR_PARKED) continue;
            dx = cars[i].x - gx; dz = cars[i].z - GATE_Z;
            if (dx * dx + dz * dz < 8.0f * 8.0f) target = 80.0f;
        }
        if (target != gateTgt[g]) { gateTgt[g] = target; sfx(SFX_GATE); }
        if (gateAng[g] < target) { gateAng[g] += 150.0f * dt; if (gateAng[g] > target) gateAng[g] = target; }
        if (gateAng[g] > target) { gateAng[g] -= 150.0f * dt; if (gateAng[g] < target) gateAng[g] = target; }
    }
    updateParticles(dt);
    updateCamera(dt);

    if (playerIdx >= 0) {
        engLevel = 0.45f + 0.45f * (keyU ? 1.0f : 0.0f);
        engSpeed = fabsf(cars[playerIdx].v) / 9.5f;
        anyRev = anyRev || cars[playerIdx].reversing;
    } else if (anyMoving) { engLevel = 0.35f; engSpeed = 0.35f; }
    audioSet(engLevel, engSpeed, anyRev, emergency);
}

/* ============================ DRAWING PRIMITIVES ========================== */
static void col(float r, float g, float b) { glColor3f(r, g, b); }
static void setSpec(float k) {
    GLfloat s[4];
    s[0] = s[1] = s[2] = k; s[3] = 1.0f;
    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, s);
}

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
    glVertex3f(x0, y, z0); glVertex3f(x0, y, z1); glVertex3f(x1, y, z1); glVertex3f(x1, y, z0);
    glEnd();
}

/* tessellated ground so the point lamps light it per-vertex */
static void tessY(float x0, float z0, float x1, float z1, float y, float step) {
    float x, z;
    glNormal3f(0, 1, 0);
    glBegin(GL_QUADS);
    for (z = z0; z < z1 - 0.001f; z += step) {
        float zn = fminf(z + step, z1);
        for (x = x0; x < x1 - 0.001f; x += step) {
            float xn = fminf(x + step, x1);
            glVertex3f(x, y, z); glVertex3f(x, y, zn); glVertex3f(xn, y, zn); glVertex3f(xn, y, z);
        }
    }
    glEnd();
}

static void quadN(const float *a, const float *b, const float *c, const float *d, float cx, float cy, float cz) {
    float ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2];
    float vx = d[0] - a[0], vy = d[1] - a[1], vz = d[2] - a[2];
    float nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
    float mx = (a[0] + b[0] + c[0] + d[0]) / 4 - cx, my = (a[1] + b[1] + c[1] + d[1]) / 4 - cy, mz = (a[2] + b[2] + c[2] + d[2]) / 4 - cz;
    float l;
    if (nx * mx + ny * my + nz * mz < 0) { nx = -nx; ny = -ny; nz = -nz; }
    l = sqrtf(nx * nx + ny * ny + nz * nz);
    if (l > 1e-6f) { nx /= l; ny /= l; nz /= l; }
    glNormal3f(nx, ny, nz);
    glBegin(GL_QUADS);
    glVertex3fv(a); glVertex3fv(b); glVertex3fv(c); glVertex3fv(d);
    glEnd();
}

/* soft additive glow that always faces the camera */
static void glowSprite(float x, float y, float z, float size, float r, float g, float b, float a) {
    float yaw = RAD(camYaw), rx = cosf(yaw), rz = -sinf(yaw);
    int i;
    glDisable(GL_LIGHTING);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE);
    glDepthMask(GL_FALSE);
    glBegin(GL_TRIANGLE_FAN);
    glColor4f(r, g, b, a);
    glVertex3f(x, y, z);
    glColor4f(r, g, b, 0.0f);
    for (i = 0; i <= 16; i++) {
        float t = i * 2.0f * PI / 16.0f, u = cosf(t) * size, w = sinf(t) * size;
        glVertex3f(x + rx * u, y + w, z + rz * u);
    }
    glEnd();
    glDepthMask(GL_TRUE);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDisable(GL_BLEND);
    glEnable(GL_LIGHTING);
}

static void signBoard(float cx, float cy, float cz, float w, float h, float br, float bg, float bb,
                      const char *txt, int posts) {
    const char *p;
    float len = 0, sc;
    for (p = txt; *p; p++) len += glutStrokeWidth(GLUT_STROKE_ROMAN, *p);
    sc = fminf(w * 0.85f / len, h * 0.60f / 119.0f);
    if (posts) {
        setSpec(0);
        col(0.25f, 0.25f, 0.28f);
        box(cx - w / 2 + 0.2f, cy / 2, cz, 0.2f, cy, 0.2f);
        box(cx + w / 2 - 0.2f, cy / 2, cz, 0.2f, cy, 0.2f);
    }
    glDisable(GL_LIGHTING);
    col(br, bg, bb);
    box(cx, cy, cz, w, h, 0.15f);
    col(br * 1.5f + 0.2f, bg * 1.5f + 0.2f, bb * 1.5f + 0.2f);
    box(cx, cy + h / 2, cz, w + 0.1f, 0.06f, 0.18f);
    box(cx, cy - h / 2, cz, w + 0.1f, 0.06f, 0.18f);
    glLineWidth(2.5f);
    col(1, 1, 1);
    glPushMatrix();
    glTranslatef(cx - len * sc / 2, cy - 52.0f * sc, cz + 0.1f);
    glScalef(sc, sc, sc);
    for (p = txt; *p; p++) glutStrokeCharacter(GLUT_STROKE_ROMAN, *p);
    glPopMatrix();
    glPushMatrix();
    glTranslatef(cx + len * sc / 2, cy - 52.0f * sc, cz - 0.1f);
    glRotatef(180, 0, 1, 0);
    glScalef(sc, sc, sc);
    for (p = txt; *p; p++) glutStrokeCharacter(GLUT_STROKE_ROMAN, *p);
    glPopMatrix();
    glEnable(GL_LIGHTING);
    glowSprite(cx, cy, cz + 0.3f, w * 0.62f, br * 1.6f, bg * 1.6f, bb * 1.6f, 0.30f);
}

static void drawTree(float x, float z, float s) {
    setSpec(0);
    glPushMatrix();
    glTranslatef(x, 0, z);
    glScalef(s, s, s);
    col(0.25f, 0.15f, 0.08f);
    box(0, 0.8f, 0, 0.35f, 1.6f, 0.35f);
    col(0.06f, 0.28f, 0.11f);
    glPushMatrix(); glTranslatef(0, 1.3f, 0); glRotatef(-90, 1, 0, 0); glutSolidCone(1.5, 3.0, 10, 2); glPopMatrix();
    col(0.09f, 0.36f, 0.15f);
    glPushMatrix(); glTranslatef(0, 2.7f, 0); glRotatef(-90, 1, 0, 0); glutSolidCone(1.1, 2.4, 10, 2); glPopMatrix();
    glPopMatrix();
}

static void arrowY(float x, float z, float h, float s) {
    glPushMatrix();
    glTranslatef(x, 0.05f, z);
    glRotatef(h, 0, 1, 0);
    glScalef(s, 1, s);
    col(0.75f, 0.75f, 0.78f);
    glNormal3f(0, 1, 0);
    glBegin(GL_QUADS);
    glVertex3f(-0.15f, 0, -1.0f); glVertex3f(-0.15f, 0, 0.2f); glVertex3f(0.15f, 0, 0.2f); glVertex3f(0.15f, 0, -1.0f);
    glEnd();
    glBegin(GL_TRIANGLES);
    glVertex3f(-0.5f, 0, 0.2f); glVertex3f(0.5f, 0, 0.2f); glVertex3f(0, 0, 1.2f);
    glEnd();
    glPopMatrix();
}

static void drawGate(float gx, float ang, const char *label, float br, float bg, float bb) {
    int i;
    setSpec(0);
    for (i = 0; i < 4; i++) {
        if (i % 2 == 0) col(0.95f, 0.78f, 0.08f); else col(0.08f, 0.08f, 0.08f);
        box(gx - 2.9f, 0.15f + 0.3f * i, GATE_Z, 0.86f, 0.3f, 0.86f);
        box(gx + 2.9f, 0.15f + 0.3f * i, GATE_Z, 0.86f, 0.3f, 0.86f);
    }
    col(0.45f, 0.45f, 0.48f);
    box(gx - 2.9f, 2.2f, GATE_Z, 0.8f, 2.0f, 0.8f);
    box(gx + 2.9f, 2.2f, GATE_Z, 0.8f, 2.0f, 0.8f);
    signBoard(gx, 3.6f, GATE_Z, 6.6f, 1.0f, br, bg, bb, label, 0);
    col(0.2f, 0.2f, 0.22f);
    box(gx - 2.5f, 0.5f, GATE_Z + 0.7f, 0.35f, 1.0f, 0.35f);
    glPushMatrix();
    glTranslatef(gx - 2.5f, 1.0f, GATE_Z + 0.7f);
    glRotatef(ang, 0, 0, 1);
    for (i = 0; i < 5; i++) {
        if (i % 2 == 0) col(0.9f, 0.1f, 0.1f); else col(0.95f, 0.95f, 0.95f);
        box(i + 0.5f, 0, 0, 1.0f, 0.14f, 0.14f);
    }
    glPopMatrix();
}

/* ============================== SCENE DRAWING ============================= */
static void drawEnvironment(void) {
    int i;
    float x, z;
    setSpec(0);
    glNormal3f(0, 1, 0);
    col(0.04f, 0.10f, 0.05f); tessY(-70, -70, 70, 70, -0.08f, 7.0f);
    col(0.17f, 0.17f, 0.19f); tessY(-22, -15, 22, 14, 0.0f, 2.0f);
    tessY(ENTRY_X - 2.5f, 13, ENTRY_X + 2.5f, 26, 0.0f, 2.0f);
    tessY(EXIT_X - 2.5f, 13, EXIT_X + 2.5f, 26, 0.0f, 2.0f);
    col(0.21f, 0.21f, 0.23f);
    tessY(-22, -8, 22, -3, 0.012f, 2.0f);
    tessY(-22, 8, 22, 13, 0.012f, 2.0f);
    tessY(16, -8, 22, 13, 0.012f, 2.0f);
    tessY(ENTRY_X - 2.5f, 13, ENTRY_X + 2.5f, 26, 0.012f, 2.0f);
    tessY(EXIT_X - 2.5f, 13, EXIT_X + 2.5f, 26, 0.012f, 2.0f);

    /* lane markings */
    col(0.85f, 0.70f, 0.10f);
    for (x = -21.0f; x < 15.0f; x += 2.4f) {
        quadY(x, -5.30f, x + 1.2f, -5.20f, 0.03f);
        quadY(x, 10.45f, x + 1.2f, 10.55f, 0.03f);
    }
    for (z = -7.0f; z < 12.0f; z += 2.4f) quadY(18.45f, z, 18.55f, z + 1.2f, 0.03f);
    arrowY(ENTRY_X, 20.5f, 180, 1.0f); arrowY(ENTRY_X, 15.0f, 180, 1.0f);
    arrowY(-5, LANE2_IN, 90, 1.0f); arrowY(6, LANE2_IN, 90, 1.0f);
    arrowY(CONN_IN_X, 4, 180, 1.0f); arrowY(CONN_IN_X, -2, 180, 1.0f);
    arrowY(10, LANE1_IN, 270, 1.0f); arrowY(-10, LANE1_IN, 270, 1.0f);
    arrowY(-8, LANE1_OUT, 90, 1.0f); arrowY(8, LANE1_OUT, 90, 1.0f);
    arrowY(-8, LANE2_OUT, 90, 1.0f); arrowY(8, LANE2_OUT, 90, 1.0f);
    arrowY(CONN_OUT_X, 2, 0, 1.0f); arrowY(CONN_OUT_X, 7, 0, 1.0f); arrowY(EXIT_X, 20.5f, 0, 1.0f);

    /* walls with a lit cap */
    col(0.34f, 0.32f, 0.37f);
    box(0, 0.6f, -15.3f, 45.2f, 1.2f, 0.6f);
    box(-22.3f, 0.6f, -0.5f, 0.6f, 1.2f, 30.0f);
    box(22.3f, 0.6f, -0.5f, 0.6f, 1.2f, 30.0f);
    box(-18.55f, 0.6f, 14.3f, 8.1f, 1.2f, 0.6f);
    box(3.5f, 0.6f, 14.3f, 26.0f, 1.2f, 0.6f);
    col(0.5f, 0.48f, 0.52f);
    box(0, 1.25f, -15.3f, 45.4f, 0.1f, 0.8f);
    box(-22.3f, 1.25f, -0.5f, 0.8f, 0.1f, 30.2f);
    box(22.3f, 1.25f, -0.5f, 0.8f, 0.1f, 30.2f);

    /* hedges */
    col(0.05f, 0.24f, 0.08f);
    box(0, 0.45f, -16.4f, 45.0f, 0.9f, 1.2f);
    box(-23.5f, 0.45f, -0.5f, 1.2f, 0.9f, 30.0f);
    box(23.5f, 0.45f, -0.5f, 1.2f, 0.9f, 30.0f);
    box(-27.0f, 0.45f, 15.5f, 11.0f, 0.9f, 1.2f);
    box(2.5f, 0.45f, 15.5f, 22.0f, 0.9f, 1.2f);

    /* trees */
    for (x = -24.0f; x <= 24.0f; x += 8.0f) drawTree(x, -19.5f, 1.0f + 0.15f * ((int)x % 3));
    for (z = -12.0f; z <= 12.0f; z += 8.0f) { drawTree(-26.5f, z, 1.1f); drawTree(26.5f, z, 1.0f); }
    drawTree(-20.0f, 18.0f, 1.0f); drawTree(-4.0f, 19.0f, 1.2f);
    drawTree(5.0f, 18.0f, 1.0f); drawTree(12.0f, 19.0f, 1.1f);

    /* EV chargers behind the EV slots */
    for (i = 20; i < 24; i++) {
        float cx = slotX(i);
        setSpec(0.3f);
        col(0.10f, 0.62f, 0.32f);
        box(cx, 0.75f, 2.3f, 0.55f, 1.5f, 0.4f);
        col(0.15f, 0.15f, 0.17f);
        box(cx, 1.55f, 2.3f, 0.6f, 0.1f, 0.45f);
        glDisable(GL_LIGHTING);
        col(0.5f, 1.0f, 0.65f);
        box(cx, 1.05f, 2.52f, 0.34f, 0.4f, 0.02f);
        glEnable(GL_LIGHTING);
    }

    /* guard booth by the entry */
    setSpec(0);
    col(0.28f, 0.30f, 0.34f);
    box(ENTRY_X + 5.2f, 1.2f, 18.5f, 2.0f, 2.4f, 2.4f);
    col(0.15f, 0.16f, 0.20f);
    box(ENTRY_X + 5.2f, 2.5f, 18.5f, 2.3f, 0.2f, 2.7f);
    glDisable(GL_LIGHTING);
    col(1.0f, 0.88f, 0.55f);
    box(ENTRY_X + 4.18f, 1.5f, 18.5f, 0.04f, 0.8f, 1.4f);
    glEnable(GL_LIGHTING);

    /* lamp posts */
    for (i = 0; i < 11; i++) {
        float dx = LAMP[i][2] - LAMP[i][0], dz = LAMP[i][3] - LAMP[i][1], len = sqrtf(dx * dx + dz * dz);
        glPushMatrix();
        glTranslatef(LAMP[i][0], 0, LAMP[i][1]);
        col(0.2f, 0.2f, 0.22f);
        glPushMatrix(); glRotatef(-90, 1, 0, 0); gluCylinder(quad, 0.13, 0.09, 5.6, 8, 1); glPopMatrix();
        glTranslatef(0, 5.6f, 0);
        glRotatef(DEG(atan2f(dx, dz)), 0, 1, 0);
        box(0, 0, len / 2, 0.12f, 0.12f, len);
        glDisable(GL_LIGHTING);
        col(1.0f, 0.92f, 0.65f);
        box(0, -0.05f, len, 0.5f, 0.14f, 0.9f);
        glEnable(GL_LIGHTING);
        glPopMatrix();
    }

    drawGate(ENTRY_X, gateAng[0], "ENTRY", 0.05f, 0.15f, 0.60f);
    drawGate(EXIT_X, gateAng[1], "EXIT", 0.60f, 0.12f, 0.08f);
    signBoard(-12.0f, 3.6f, 2.5f, 7.2f, 1.1f, 0.15f, 0.25f, 0.75f, "ACCESSIBLE", 1);
    signBoard(-4.0f, 3.6f, 2.5f, 7.2f, 1.1f, 0.65f, 0.50f, 0.05f, "STANDARD", 1);
    signBoard(8.0f, 3.6f, 2.5f, 14.4f, 1.1f, 0.05f, 0.45f, 0.25f, "EV CHARGING", 1);
    signBoard(0.0f, 3.4f, -14.2f, 12.0f, 1.0f, 0.65f, 0.50f, 0.05f, "STANDARD PARKING", 0);
}

static void drawSlotPaint(void) {
    int s;
    setSpec(0);
    col(0.04f, 0.30f, 0.20f);
    tessY(slotX(20) - 2, ROW_Z[2] - SLOT_L / 2, slotX(23) + 2, ROW_Z[2] + SLOT_L / 2, 0.02f, 1.5f);
    col(0.05f, 0.16f, 0.58f);
    tessY(slotX(16) - 2, ROW_Z[2] - SLOT_L / 2, slotX(17) + 2, ROW_Z[2] + SLOT_L / 2, 0.02f, 1.5f);
    col(0.86f, 0.86f, 0.88f);
    for (s = 0; s < NSLOT; s++) {
        float sx = slotX(s), sz = slotZ(s), hw = SLOT_W / 2, hl = SLOT_L / 2;
        float back = (s / COLS == 1) ? sz + hl : sz - hl;
        quadY(sx - hw - 0.06f, sz - hl, sx - hw + 0.06f, sz + hl, 0.045f);
        quadY(sx + hw - 0.06f, sz - hl, sx + hw + 0.06f, sz + hl, 0.045f);
        quadY(sx - hw, back - 0.06f, sx + hw, back + 0.06f, 0.045f);
    }
    /* ground icons: EV text, wheelchair */
    glDisable(GL_LIGHTING);
    glLineWidth(3.0f);
    col(0.9f, 1.0f, 0.9f);
    for (s = 20; s < 24; s++) {
        const char *t = "EV", *p;
        float len = 0, sc = 0.0085f;
        for (p = t; *p; p++) len += glutStrokeWidth(GLUT_STROKE_ROMAN, *p);
        glPushMatrix();
        glTranslatef(slotX(s) - len * sc / 2, 0.06f, slotZ(s) + 0.5f);
        glRotatef(-90, 1, 0, 0);
        glScalef(sc, sc, sc);
        for (p = t; *p; p++) glutStrokeCharacter(GLUT_STROKE_ROMAN, *p);
        glPopMatrix();
    }
    col(1, 1, 1);
    for (s = 16; s < 18; s++) {
        int i;
        glPushMatrix();
        glTranslatef(slotX(s), 0.06f, slotZ(s));
        glRotatef(-90, 1, 0, 0);
        glScalef(1.5f, 1.5f, 1.5f);
        glBegin(GL_LINE_LOOP);
        for (i = 0; i < 14; i++) glVertex2f(-0.05f + 0.13f * cosf(i * 2 * PI / 14), 0.62f + 0.13f * sinf(i * 2 * PI / 14));
        glEnd();
        glBegin(GL_LINE_STRIP);
        glVertex2f(-0.05f, 0.45f); glVertex2f(-0.05f, 0.0f); glVertex2f(0.3f, 0.0f); glVertex2f(0.45f, -0.35f);
        glEnd();
        glBegin(GL_LINE_STRIP);
        glVertex2f(-0.05f, 0.3f); glVertex2f(0.25f, 0.3f);
        glEnd();
        glBegin(GL_LINE_STRIP);
        for (i = 3; i < 13; i++) glVertex2f(-0.1f + 0.33f * cosf(i * 2 * PI / 14 + 0.7f), -0.1f + 0.33f * sinf(i * 2 * PI / 14 + 0.7f));
        glEnd();
        glPopMatrix();
    }
    glEnable(GL_LIGHTING);
}

/* status overlays + sensor LEDs */
static void drawSlotStatus(void) {
    int s;
    glDisable(GL_LIGHTING);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_FALSE);
    for (s = 0; s < NSLOT; s++) {
        float sx = slotX(s), sz = slotZ(s), hw = SLOT_W / 2 - 0.1f, hl = SLOT_L / 2 - 0.1f;
        float r = 0.1f, g = 1.0f, b = 0.25f, a = 0.0f;
        float fz = (s / COLS == 1) ? sz - hl + 0.15f : sz + hl - 0.15f;
        int st = slotState[s];
        if (st == SLOT_OCCUPIED) { r = 1.0f; g = 0.1f; b = 0.1f; a = 0.30f; }
        else if (st == SLOT_RESERVED || st == SLOT_LEAVING) {
            float k = 0.6f + 0.4f * sinf(animTime * 8.0f);
            r = 1.0f; g = 0.55f; b = 0.05f; a = 0.25f * k;
        }
        if (emergency) {
            float k = (sinf(animTime * 10.0f) > 0) ? 1.0f : 0.2f;
            r = 1.0f; g = 0.05f; b = 0.05f; a = 0.35f * k;
        }
        if (a > 0.0f) {
            glColor4f(r, g, b, a);
            quadY(sx - hw, sz - hl, sx + hw, sz + hl, 0.06f);
        }
        glColor4f(r, g, b, 1.0f);
        quadY(sx - 0.9f, fz - 0.08f, sx + 0.9f, fz + 0.08f, 0.075f);
    }
    glBlendFunc(GL_SRC_ALPHA, GL_ONE);
    for (s = 0; s < NSLOT; s++) {
        float sx = slotX(s), sz = slotZ(s), hl = SLOT_L / 2 - 0.1f;
        float fz = (s / COLS == 1) ? sz - hl + 0.15f : sz + hl - 0.15f;
        int st = slotState[s];
        if (st == SLOT_OCCUPIED) glColor4f(1.0f, 0.1f, 0.1f, 0.35f);
        else if (st == SLOT_FREE) glColor4f(0.1f, 1.0f, 0.3f, 0.35f);
        else glColor4f(1.0f, 0.55f, 0.05f, 0.35f);
        quadY(sx - 1.3f, fz - 0.5f, sx + 1.3f, fz + 0.5f, 0.07f);
    }
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_TRUE);
    glDisable(GL_BLEND);
    glEnable(GL_LIGHTING);
}

static void drawCar(const Car *c) {
    int sx, sz;
    float B0[3] = {-0.82f, 0.85f, -1.15f}, B1[3] = {0.82f, 0.85f, -1.15f}, B2[3] = {0.82f, 0.85f, 0.85f}, B3[3] = {-0.82f, 0.85f, 0.85f};
    float T0[3] = {-0.68f, 1.38f, -0.85f}, T1[3] = {0.68f, 1.38f, -0.85f}, T2[3] = {0.68f, 1.38f, 0.25f}, T3[3] = {-0.68f, 1.38f, 0.25f};
    int moving = (c->state != CAR_PARKED);
    glPushMatrix();
    glTranslatef(c->x, 0.0f, c->z);
    glRotatef(c->h, 0, 1, 0);
    setSpec(0.55f);
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 70.0f);
    col(c->r, c->g, c->b);
    box(0, 0.52f, 0, 1.84f, 0.5f, 4.1f);
    box(0, 0.82f, 1.15f, 1.72f, 0.12f, 1.5f);
    box(0, 0.82f, -1.5f, 1.72f, 0.12f, 0.9f);
    col(0.06f, 0.10f, 0.16f);
    quadN(B3, B2, T2, T3, 0, 1.1f, -0.3f);
    quadN(B0, B1, T1, T0, 0, 1.1f, -0.3f);
    quadN(B0, B3, T3, T0, 0, 1.1f, -0.3f);
    quadN(B1, B2, T2, T1, 0, 1.1f, -0.3f);
    col(c->r * 0.9f, c->g * 0.9f, c->b * 0.9f);
    quadN(T0, T1, T2, T3, 0, 1.1f, -0.3f);
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 20.0f);
    setSpec(0.0f);
    col(0.05f, 0.05f, 0.06f);
    box(0, 0.38f, 2.05f, 1.84f, 0.24f, 0.14f);
    box(0, 0.38f, -2.05f, 1.84f, 0.24f, 0.14f);
    col(c->r, c->g, c->b);
    box(-1.0f, 1.0f, 0.55f, 0.12f, 0.1f, 0.2f);
    box(1.0f, 1.0f, 0.55f, 0.12f, 0.1f, 0.2f);
    for (sx = -1; sx <= 1; sx += 2)
        for (sz = -1; sz <= 1; sz += 2) {
            glPushMatrix();
            glTranslatef(sx * 0.92f, 0.36f, sz * 1.3f);
            if (sz > 0) glRotatef(c->steer, 0, 1, 0);
            glRotatef(90, 0, 1, 0);
            glTranslatef(0, 0, -0.12f);
            col(0.04f, 0.04f, 0.045f);
            gluCylinder(quad, 0.36, 0.36, 0.24, 14, 1);
            gluDisk(quad, 0, 0.36, 14, 1);
            glTranslatef(0, 0, 0.24f);
            gluDisk(quad, 0, 0.36, 14, 1);
            col(0.62f, 0.62f, 0.68f);
            glTranslatef(0, 0, 0.004f);
            gluDisk(quad, 0, 0.2, 12, 1);
            glTranslatef(0, 0, -0.248f);
            gluDisk(quad, 0, 0.2, 12, 1);
            glPopMatrix();
        }
    glDisable(GL_LIGHTING);
    col(1.0f, 0.95f, 0.75f);
    box(-0.6f, 0.66f, 2.08f, 0.4f, 0.16f, 0.05f);
    box(0.6f, 0.66f, 2.08f, 0.4f, 0.16f, 0.05f);
    if (c->braking) col(1.0f, 0.12f, 0.08f); else if (moving) col(0.75f, 0.06f, 0.05f); else col(0.35f, 0.03f, 0.03f);
    box(-0.6f, 0.66f, -2.08f, 0.4f, 0.16f, 0.05f);
    box(0.6f, 0.66f, -2.08f, 0.4f, 0.16f, 0.05f);
    glEnable(GL_LIGHTING);
    glPopMatrix();
}

static void drawShadows(void) {
    int i;
    glDisable(GL_LIGHTING);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_FALSE);
    for (i = 0; i < MAXCARS; i++) {
        if (!cars[i].active) continue;
        glPushMatrix();
        glTranslatef(cars[i].x, 0.07f, cars[i].z);
        glRotatef(cars[i].h, 0, 1, 0);
        glColor4f(0, 0, 0, 0.5f);
        glBegin(GL_QUADS);
        glVertex3f(-1.05f, 0, -2.2f); glVertex3f(-1.05f, 0, 2.2f); glVertex3f(1.05f, 0, 2.2f); glVertex3f(1.05f, 0, -2.2f);
        glEnd();
        glPopMatrix();
    }
    glDepthMask(GL_TRUE);
    glDisable(GL_BLEND);
    glEnable(GL_LIGHTING);
}

static void drawGuidance(void) {
    Pt path[MAXWP + 2], w[MAXWP];
    int np = 0, n, i, k, tgt;
    unsigned short pat;
    if (emergency) return;
    if (playerIdx >= 0) {
        tgt = playerTarget;
        if (tgt < 0) return;
        n = buildInbound(tgt, w);
        path[np].x = cars[playerIdx].x; path[np].z = cars[playerIdx].z; np++;
        for (i = playerRoute; i < n; i++) path[np++] = w[i];
    } else {
        tgt = (slotState[selSlot] == SLOT_FREE) ? selSlot : nearestFreeSlot();
        if (tgt < 0) return;
        n = buildInbound(tgt, w);
        path[np].x = ENTRY_X; path[np].z = 20.0f; np++;
        for (i = 0; i < n; i++) path[np++] = w[i];
    }
    k = (int)(animTime * 12.0f) % 16;
    pat = (unsigned short)(((0x00FFu << k) | (0x00FFu >> (16 - k))) & 0xFFFFu);
    glDisable(GL_LIGHTING);
    glEnable(GL_LINE_STIPPLE);
    glLineStipple(2, pat);
    glLineWidth(4.5f);
    col(0.2f, 1.0f, 0.3f);
    glBegin(GL_LINE_STRIP);
    for (i = 0; i < np; i++) glVertex3f(path[i].x, 0.15f, path[i].z);
    glEnd();
    glDisable(GL_LINE_STIPPLE);
    glPushMatrix();
    glTranslatef(slotX(tgt), 3.0f + 0.3f * sinf(animTime * 4.0f), slotZ(tgt));
    glRotatef(90, 1, 0, 0);
    glutSolidCone(0.55, 1.1, 12, 1);
    glPopMatrix();
    glEnable(GL_LIGHTING);
    glowSprite(slotX(tgt), 2.4f, slotZ(tgt), 1.4f, 0.2f, 1.0f, 0.3f, 0.4f);
}

static void drawOutline(int s, float r, float g, float b, float pad) {
    float x = slotX(s), z = slotZ(s), hw = SLOT_W / 2 + pad, hl = SLOT_L / 2 + pad;
    glColor3f(r, g, b);
    glBegin(GL_LINE_LOOP);
    glVertex3f(x - hw, 0.12f, z - hl); glVertex3f(x + hw, 0.12f, z - hl);
    glVertex3f(x + hw, 0.12f, z + hl); glVertex3f(x - hw, 0.12f, z + hl);
    glEnd();
}

static void drawSelector(void) {
    float pulse = 0.6f + 0.4f * sinf(animTime * 5.0f);
    int s = selSlot;
    float x = slotX(s), z = slotZ(s);
    glDisable(GL_LIGHTING);
    glLineWidth(3.5f);
    if (playerIdx < 0) {
        drawOutline(s, 0.2f * pulse + 0.1f, pulse, pulse, 0.15f);
        glEnable(GL_BLEND);
        glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
        glDepthMask(GL_FALSE);
        glColor4f(0.2f, 1.0f, 1.0f, 0.08f + 0.06f * pulse);
        box(x, 1.2f, z, SLOT_W + 0.3f, 2.4f, SLOT_L + 0.3f);
        glDepthMask(GL_TRUE);
        glDisable(GL_BLEND);
        col(0.2f, 1.0f, 1.0f);
        glPushMatrix();
        glTranslatef(x, 3.7f + 0.3f * sinf(animTime * 4.0f), z);
        glRotatef(90, 1, 0, 0);
        glutSolidCone(0.45, 0.9, 12, 1);
        glPopMatrix();
    } else if (playerSlotUnder >= 0) {
        int u = playerSlotUnder;
        if (slotState[u] != SLOT_FREE) drawOutline(u, 1.0f, 0.2f, 0.2f, 0.1f);
        else if (playerAligned) drawOutline(u, 0.2f, 1.0f, 0.3f, 0.1f);
        else drawOutline(u, 1.0f, 0.85f, 0.1f, 0.1f);
    }
    glEnable(GL_LIGHTING);
}

static void drawEffects(void) {
    int i;
    float yaw = RAD(camYaw), rx = cosf(yaw), rz = -sinf(yaw);
    /* lamp glows */
    for (i = 0; i < 11; i++) {
        glowSprite(LAMP[i][2], 5.5f, LAMP[i][3], 2.2f, 1.0f, 0.85f, 0.5f, 0.55f);
    }
    for (i = 0; i < 4; i++) {
        float wx = -18.0f + i * 12.0f;
        col(0, 0, 0);
        glowSprite(wx, 1.0f, -14.9f, 1.2f, 1.0f, 0.8f, 0.4f, 0.35f);
    }
    for (i = 20; i < 24; i++) glowSprite(slotX(i), 1.2f, 2.6f, 0.9f, 0.3f, 1.0f, 0.5f, 0.45f);

    /* car lights and beams */
    for (i = 0; i < MAXCARS; i++) {
        const Car *c = &cars[i];
        float fx, fz, lx, lz;
        int lit;
        if (!c->active) continue;
        lit = (c->state != CAR_PARKED) && !(c->state == CAR_LEAVING && c->cur == 0);
        fx = sinf(RAD(c->h)); fz = cosf(RAD(c->h));
        lx = cosf(RAD(c->h)); lz = -sinf(RAD(c->h));
        if (c->state != CAR_PARKED) {
            float k = c->braking ? 0.75f : 0.30f;
            glowSprite(c->x - fx * 2.15f + lx * 0.6f, 0.66f, c->z - fz * 2.15f + lz * 0.6f, 0.9f, 1.0f, 0.1f, 0.05f, k);
            glowSprite(c->x - fx * 2.15f - lx * 0.6f, 0.66f, c->z - fz * 2.15f - lz * 0.6f, 0.9f, 1.0f, 0.1f, 0.05f, k);
            if (c->reversing) glowSprite(c->x - fx * 2.2f, 0.7f, c->z - fz * 2.2f, 1.0f, 1.0f, 1.0f, 1.0f, 0.55f);
        }
        if (lit) {
            glowSprite(c->x + fx * 2.15f + lx * 0.6f, 0.66f, c->z + fz * 2.15f + lz * 0.6f, 1.1f, 1.0f, 0.95f, 0.7f, 0.55f);
            glowSprite(c->x + fx * 2.15f - lx * 0.6f, 0.66f, c->z + fz * 2.15f - lz * 0.6f, 1.1f, 1.0f, 0.95f, 0.7f, 0.55f);
            glDisable(GL_LIGHTING);
            glEnable(GL_BLEND);
            glBlendFunc(GL_SRC_ALPHA, GL_ONE);
            glDepthMask(GL_FALSE);
            glPushMatrix();
            glTranslatef(c->x, 0.1f, c->z);
            glRotatef(c->h, 0, 1, 0);
            glBegin(GL_TRIANGLES);
            glColor4f(1.0f, 0.95f, 0.7f, 0.28f); glVertex3f(0, 0, 2.0f);
            glColor4f(1.0f, 0.95f, 0.7f, 0.0f); glVertex3f(-2.6f, 0, 10.0f);
            glColor4f(1.0f, 0.95f, 0.7f, 0.0f); glVertex3f(2.6f, 0, 10.0f);
            glEnd();
            glPopMatrix();
            glDepthMask(GL_TRUE);
            glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
            glDisable(GL_BLEND);
            glEnable(GL_LIGHTING);
        }
    }

    /* particles */
    glDisable(GL_LIGHTING);
    glEnable(GL_BLEND);
    glDepthMask(GL_FALSE);
    for (i = 0; i < MAXPART; i++) {
        const Particle *p = &parts[i];
        float a, s;
        if (p->life <= 0) continue;
        a = p->life / p->maxl;
        s = p->size;
        glBlendFunc(GL_SRC_ALPHA, p->kind == 0 ? GL_ONE : GL_ONE_MINUS_SRC_ALPHA);
        glColor4f(p->r, p->g, p->b, p->kind == 0 ? a : a * 0.35f);
        glBegin(GL_QUADS);
        glVertex3f(p->x - rx * s, p->y - s, p->z - rz * s);
        glVertex3f(p->x + rx * s, p->y - s, p->z + rz * s);
        glVertex3f(p->x + rx * s, p->y + s, p->z + rz * s);
        glVertex3f(p->x - rx * s, p->y + s, p->z - rz * s);
        glEnd();
    }
    /* expanding rings */
    glBlendFunc(GL_SRC_ALPHA, GL_ONE);
    for (i = 0; i < 8; i++) {
        int k;
        float rad;
        if (!rings[i].on) continue;
        rad = 0.8f + rings[i].age * 6.5f;
        glLineWidth(4.0f);
        glColor4f(rings[i].r, rings[i].g, rings[i].b, 1.0f - rings[i].age);
        glBegin(GL_LINE_LOOP);
        for (k = 0; k < 48; k++) glVertex3f(rings[i].x + cosf(k * 2 * PI / 48) * rad, 0.15f, rings[i].z + sinf(k * 2 * PI / 48) * rad);
        glEnd();
    }
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_TRUE);
    glDisable(GL_BLEND);
    glEnable(GL_LIGHTING);
}

/* ================================== HUD =================================== */
static void hudBegin(void) {
    glDisable(GL_FOG);
    glMatrixMode(GL_PROJECTION); glPushMatrix(); glLoadIdentity(); gluOrtho2D(0, winW, 0, winH);
    glMatrixMode(GL_MODELVIEW); glPushMatrix(); glLoadIdentity();
    glDisable(GL_LIGHTING); glDisable(GL_DEPTH_TEST);
    glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
}
static void hudEnd(void) {
    glDisable(GL_BLEND); glEnable(GL_DEPTH_TEST); glEnable(GL_LIGHTING); glEnable(GL_FOG);
    glMatrixMode(GL_PROJECTION); glPopMatrix();
    glMatrixMode(GL_MODELVIEW); glPopMatrix();
}
static void hudText(float x, float y, void *font, const char *s) {
    glRasterPos2f(x, winH - y);
    for (; *s; s++) glutBitmapCharacter(font, *s);
}
static void hudPanel(float x, float y, float w, float h) {
    glColor4f(0.03f, 0.05f, 0.09f, 0.78f);
    glBegin(GL_QUADS);
    glVertex2f(x, winH - y); glVertex2f(x + w, winH - y); glVertex2f(x + w, winH - y - h); glVertex2f(x, winH - y - h);
    glEnd();
    glColor4f(0.35f, 0.45f, 0.65f, 0.9f);
    glLineWidth(1.5f);
    glBegin(GL_LINE_LOOP);
    glVertex2f(x, winH - y); glVertex2f(x + w, winH - y); glVertex2f(x + w, winH - y - h); glVertex2f(x, winH - y - h);
    glEnd();
}
static void hudSwatch(float x, float y, float r, float g, float b) {
    glColor3f(r, g, b);
    glBegin(GL_QUADS);
    glVertex2f(x, winH - y); glVertex2f(x + 18, winH - y); glVertex2f(x + 18, winH - y - 18); glVertex2f(x, winH - y - 18);
    glEnd();
}
static void hudRow(float x, float y, const char *label, const char *value) {
    glColor3f(0.85f, 0.88f, 0.95f);
    hudText(x, y, GLUT_BITMAP_HELVETICA_18, label);
    glColor3f(1, 1, 1);
    hudText(x + 190, y, GLUT_BITMAP_HELVETICA_18, value);
}
static void legendRow(float x, float y, float r, float g, float b, const char *t) {
    hudSwatch(x + 14, y - 14, r, g, b);
    glColor3f(1, 1, 1);
    hudText(x + 44, y, GLUT_BITMAP_HELVETICA_18, t);
}

static void drawHUD(void) {
    int s, i, nFree = 0, nRes = 0, nOcc = 0, nLeav = 0, evFree = 0, evTot = 0, accFree = 0, accTot = 0, moving = 0;
    char buf[120], nm[8];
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
    for (i = 0; i < MAXCARS; i++) if (cars[i].active && cars[i].state != CAR_PARKED) moving++;

    hudBegin();
    if (flashAlpha > 0) {
        glColor4f(1, 0.1f, 0.05f, flashAlpha);
        glBegin(GL_QUADS); glVertex2f(0, 0); glVertex2f(winW, 0); glVertex2f(winW, winH); glVertex2f(0, winH); glEnd();
    }
    if (emergency) {
        float a = 0.10f + 0.08f * sinf(animTime * 8.0f);
        glColor4f(1, 0, 0, a);
        glBegin(GL_QUADS); glVertex2f(0, 0); glVertex2f(winW, 0); glVertex2f(winW, winH); glVertex2f(0, winH); glEnd();
    }

    hudPanel(16, 16, 330, 322);
    glColor3f(1, 1, 1);
    hudText(32, 46, GLUT_BITMAP_TIMES_ROMAN_24, "NaviPark");
    glColor3f(0.75f, 0.85f, 1.0f);
    hudText(32, 66, GLUT_BITMAP_HELVETICA_12, "3D Smart Parking System (C / OpenGL)");
    y = 96;
    sprintf(buf, "%d", NSLOT); hudRow(32, y, "Total Slots", buf); y += 24;
    sprintf(buf, "%d", nFree); hudRow(32, y, "Available", buf); y += 24;
    sprintf(buf, "%d", nOcc); hudRow(32, y, "Occupied", buf); y += 24;
    sprintf(buf, "%d  (%d moving)", nRes + nLeav, moving); hudRow(32, y, "Reserved / Busy", buf); y += 24;
    sprintf(buf, "%d / %d free", evFree, evTot); hudRow(32, y, "EV Slots", buf); y += 24;
    sprintf(buf, "%d / %d free", accFree, accTot); hudRow(32, y, "Accessible", buf); y += 24;
    sprintf(buf, "%d %%", (nOcc * 100) / NSLOT); hudRow(32, y, "Occupancy", buf); y += 30;
    if (playerIdx >= 0 && playerTarget >= 0) {
        slotName(playerTarget, nm);
        sprintf(buf, "Target: %s  [%s]", nm, typeName(slotTypeOf(playerTarget)));
        glColor3f(0.3f, 1.0f, 0.4f);
    } else {
        const char *st;
        slotName(selSlot, nm);
        st = slotState[selSlot] == SLOT_FREE ? "FREE" : slotState[selSlot] == SLOT_OCCUPIED ? "OCCUPIED" : slotState[selSlot] == SLOT_RESERVED ? "CAR ARRIVING" : "CAR LEAVING";
        sprintf(buf, "Selected: %s [%s] - %s", nm, typeName(slotTypeOf(selSlot)), st);
        glColor3f(0.3f, 1.0f, 1.0f);
    }
    hudText(32, y, GLUT_BITMAP_HELVETICA_18, buf);

    x = winW - 16 - 255;
    hudPanel(x, 16, 255, 236);
    y = 44;
    legendRow(x, y, 0.1f, 1.0f, 0.3f, "Free (sensor green)"); y += 28;
    legendRow(x, y, 1.0f, 0.1f, 0.1f, "Occupied (red)"); y += 28;
    legendRow(x, y, 1.0f, 0.55f, 0.05f, "Arriving / Leaving"); y += 28;
    legendRow(x, y, 0.04f, 0.30f, 0.20f, "EV Charging Zone"); y += 28;
    legendRow(x, y, 0.05f, 0.16f, 0.58f, "Accessible Zone"); y += 28;
    legendRow(x, y, 0.2f, 1.0f, 1.0f, "Selected Slot"); y += 28;
    legendRow(x, y, 0.2f, 1.0f, 0.3f, "Navigation Path");

    hudPanel(16, winH - 16 - 258, 410, 258);
    y = winH - 16 - 258 + 26;
    glColor3f(1, 1, 1); hudText(30, y, GLUT_BITMAP_HELVETICA_18, "Controls"); y += 22;
    glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, GLUT_BITMAP_HELVETICA_12, "NO CAR:  LEFT/RIGHT select   UP new car   DOWN remove   A auto-valet"); y += 17;
    glColor3f(0.85f, 0.9f, 1.0f);
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "PGUP/PGDN : jump row"); y += 20;
    glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, GLUT_BITMAP_HELVETICA_12, "DRIVING:"); y += 17;
    glColor3f(0.85f, 0.9f, 1.0f);
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "UP gas | DOWN brake/reverse | LEFT/RIGHT steer"); y += 17;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "SPACE handbrake | H horn | T change target slot"); y += 17;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "C camera (overview / follow / chase) | X cancel car"); y += 20;
    glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, GLUT_BITMAP_HELVETICA_12, "ALWAYS:"); y += 17;
    glColor3f(0.85f, 0.9f, 1.0f);
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "Mouse drag/wheel orbit & zoom | R reset camera"); y += 17;
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, "E emergency | M sound on/off | P screenshot | ESC exit");
    y += 20;
    sprintf(buf, "Sound: %s", audioMuted() ? "OFF" : "ON");
    glColor3f(0.6f, 1.0f, 0.7f);
    hudText(30, y, GLUT_BITMAP_HELVETICA_12, buf);

    if (playerIdx >= 0) {
        const Car *c = &cars[playerIdx];
        float px = winW - 16 - 300, py = winH - 16 - 150;
        hudPanel(px, py, 300, 150);
        glColor3f(1, 1, 1);
        hudText(px + 16, py + 28, GLUT_BITMAP_HELVETICA_18, "YOUR CAR");
        sprintf(buf, "%d km/h", (int)(fabsf(c->v) * 8.0f));
        glColor3f(0.3f, 1.0f, 0.9f);
        hudText(px + 16, py + 62, GLUT_BITMAP_TIMES_ROMAN_24, buf);
        sprintf(buf, "Gear: %s", c->v < -0.15f ? "R" : (c->v > 0.15f ? "D" : "N"));
        glColor3f(1, 1, 1);
        hudText(px + 180, py + 62, GLUT_BITMAP_HELVETICA_18, buf);
        glColor3f(0.3f, 0.35f, 0.45f);
        glBegin(GL_QUADS);
        glVertex2f(px + 16, winH - py - 78); glVertex2f(px + 284, winH - py - 78);
        glVertex2f(px + 284, winH - py - 88); glVertex2f(px + 16, winH - py - 88);
        glEnd();
        glColor3f(0.3f, 1.0f, 0.5f);
        glBegin(GL_QUADS);
        glVertex2f(px + 16, winH - py - 78); glVertex2f(px + 16 + 268 * fminf(1.0f, fabsf(c->v) / 9.5f), winH - py - 78);
        glVertex2f(px + 16 + 268 * fminf(1.0f, fabsf(c->v) / 9.5f), winH - py - 88); glVertex2f(px + 16, winH - py - 88);
        glEnd();
        if (hint[0]) glColor3f(playerAligned ? 0.3f : 1.0f, playerAligned ? 1.0f : 0.85f, playerAligned ? 0.4f : 0.2f);
        else glColor3f(0.8f, 0.85f, 0.95f);
        hudText(px + 16, py + 116, GLUT_BITMAP_HELVETICA_12, hint[0] ? hint : "Drive to the green arrow and park inside the lines");
        if (c->parkTimer > 0) {
            glColor3f(0.3f, 1.0f, 0.4f);
            glBegin(GL_QUADS);
            glVertex2f(px + 16, winH - py - 128); glVertex2f(px + 16 + 268 * fminf(1.0f, c->parkTimer / 0.9f), winH - py - 128);
            glVertex2f(px + 16 + 268 * fminf(1.0f, c->parkTimer / 0.9f), winH - py - 138); glVertex2f(px + 16, winH - py - 138);
            glEnd();
        }
    }

    if (msgTimer > 0.0f) {
        float w = (float)glutBitmapLength(GLUT_BITMAP_HELVETICA_18, (const unsigned char *)msg);
        float mx = (winW - w) / 2;
        if (mx < 440) mx = 440;
        hudPanel(mx - 16, winH - 16 - 40, w + 32, 40);
        glColor3f(1.0f, 0.95f, 0.6f);
        hudText(mx, winH - 16 - 14, GLUT_BITMAP_HELVETICA_18, msg);
    }
    if (emergency && sinf(animTime * 8.0f) > -0.3f) {
        const char *t = "EMERGENCY EVACUATION ACTIVE";
        float w = (float)glutBitmapLength(GLUT_BITMAP_TIMES_ROMAN_24, (const unsigned char *)t);
        glColor4f(0.7f, 0, 0, 0.85f);
        glBegin(GL_QUADS);
        glVertex2f((winW - w) / 2 - 20, winH - 16); glVertex2f((winW + w) / 2 + 20, winH - 16);
        glVertex2f((winW + w) / 2 + 20, winH - 62); glVertex2f((winW - w) / 2 - 20, winH - 62);
        glEnd();
        glColor3f(1, 1, 1);
        hudText((winW - w) / 2, 48, GLUT_BITMAP_TIMES_ROMAN_24, t);
    }
    hudEnd();
}

/* =============================== CALLBACKS ================================ */
static void display(void) {
    int i, k;
    float yaw = RAD(camYaw), pit = RAD(camPitch);
    GLfloat moon[] = {-0.3f, 1.0f, 0.5f, 0.0f};
    glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
    glMatrixMode(GL_MODELVIEW);
    glLoadIdentity();
    gluLookAt(camTX + camRCur * cosf(pit) * sinf(yaw), camRCur * sinf(pit), camTZ + camRCur * cosf(pit) * cosf(yaw),
              camTX, 0, camTZ, 0, 1, 0);
    glLightfv(GL_LIGHT0, GL_POSITION, moon);
    for (k = 0; k < 7; k++) {
        GLfloat pos[4];
        pos[0] = LAMP[LIT[k]][2]; pos[1] = 5.4f; pos[2] = LAMP[LIT[k]][3]; pos[3] = 1.0f;
        glLightfv(GL_LIGHT1 + k, GL_POSITION, pos);
    }
    drawEnvironment();
    drawSlotPaint();
    drawSlotStatus();
    drawShadows();
    for (i = 0; i < MAXCARS; i++) if (cars[i].active) drawCar(&cars[i]);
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
    case GLUT_KEY_LEFT:
        keyL = 1;
        if (playerIdx < 0) { selSlot = (selSlot + NSLOT - 1) % NSLOT; sfx(SFX_BLIP); }
        break;
    case GLUT_KEY_RIGHT:
        keyR = 1;
        if (playerIdx < 0) { selSlot = (selSlot + 1) % NSLOT; sfx(SFX_BLIP); }
        break;
    case GLUT_KEY_UP:
        if (playerIdx < 0) spawnPlayer();
        keyU = 1;
        break;
    case GLUT_KEY_DOWN:
        if (playerIdx < 0) removeCar();
        keyD = 1;
        break;
    case GLUT_KEY_PAGE_UP: if (playerIdx < 0) { selSlot = (selSlot + NSLOT - COLS) % NSLOT; sfx(SFX_BLIP); } break;
    case GLUT_KEY_PAGE_DOWN: if (playerIdx < 0) { selSlot = (selSlot + COLS) % NSLOT; sfx(SFX_BLIP); } break;
    default: break;
    }
}

static void specialUp(int key, int x, int y) {
    (void)x; (void)y;
    switch (key) {
    case GLUT_KEY_LEFT: keyL = 0; break;
    case GLUT_KEY_RIGHT: keyR = 0; break;
    case GLUT_KEY_UP: keyU = 0; break;
    case GLUT_KEY_DOWN: keyD = 0; break;
    default: break;
    }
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
    else if (key == ' ') keyBrake = 1;
    else if (key == 'r' || key == 'R') { camYaw = -12; camPitch = 48; camRMode[0] = 56; camRMode[1] = 26; camRMode[2] = 18; }
    else if (key == 'e' || key == 'E') toggleEmergency();
    else if (key == 'p' || key == 'P') saveScreenshot();
    else if (key == 'm' || key == 'M') { audioToggleMute(); setMsg("Sound %s", audioMuted() ? "OFF" : "ON"); }
    else if (key == 'a' || key == 'A') valetPark();
    else if (key == 'h' || key == 'H') { sfx(SFX_HORN); if (playerIdx >= 0) addRing(cars[playerIdx].x, cars[playerIdx].z, 1.0f, 1.0f, 0.6f); }
    else if (key == 'c' || key == 'C') { if (playerIdx >= 0) { camMode = (camMode + 1) % 3; sfx(SFX_BLIP); } }
    else if (key == 'x' || key == 'X') { if (playerIdx >= 0) removePlayerCar("Your car was removed."); }
    else if (key == 't' || key == 'T') {
        if (playerIdx >= 0) {
            int k, t = playerTarget;
            for (k = 1; k <= NSLOT; k++) {
                int c = (t + k + NSLOT) % NSLOT;
                if (slotState[c] == SLOT_FREE) { playerTarget = c; playerRoute = 0; break; }
            }
            sfx(SFX_BLIP);
        }
    }
}

static void keyboardUp(unsigned char key, int x, int y) {
    (void)x; (void)y;
    if (key == ' ') keyBrake = 0;
}

static void mouse(int button, int state, int x, int y) {
    if (button == GLUT_LEFT_BUTTON) { dragging = (state == GLUT_DOWN); lastMX = x; lastMY = y; }
}

static void motion(int x, int y) {
    if (!dragging) return;
    camYaw -= (x - lastMX) * 0.4f;
    camPitch += (y - lastMY) * 0.4f;
    camPitch = clampf(camPitch, 8.0f, 89.0f);
    lastMX = x; lastMY = y;
}

static void wheel(int wheelNo, int dir, int x, int y) {
    (void)wheelNo; (void)x; (void)y;
    camRMode[camMode] = clampf(camRMode[camMode] - dir * 2.5f, 10.0f, 130.0f);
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
    int s, k;
    GLfloat moonA[] = {0.10f, 0.12f, 0.20f, 1.0f}, moonD[] = {0.30f, 0.35f, 0.55f, 1.0f};
    GLfloat lampD[] = {1.0f, 0.82f, 0.50f, 1.0f}, black[] = {0, 0, 0, 1};
    GLfloat gAmb[] = {0.16f, 0.17f, 0.24f, 1.0f}, fogC[] = {0.02f, 0.03f, 0.07f, 1.0f};

    quad = gluNewQuadric();
    glClearColor(0.02f, 0.03f, 0.07f, 1.0f);
    glEnable(GL_DEPTH_TEST);
    glEnable(GL_NORMALIZE);
    glEnable(GL_LINE_SMOOTH);
    glHint(GL_LINE_SMOOTH_HINT, GL_NICEST);
    glShadeModel(GL_SMOOTH);
    glLightModelfv(GL_LIGHT_MODEL_AMBIENT, gAmb);

    glEnable(GL_LIGHTING);
    glEnable(GL_LIGHT0);
    glLightfv(GL_LIGHT0, GL_AMBIENT, moonA);
    glLightfv(GL_LIGHT0, GL_DIFFUSE, moonD);
    for (k = 0; k < 7; k++) {
        glEnable(GL_LIGHT1 + k);
        glLightfv(GL_LIGHT1 + k, GL_AMBIENT, black);
        glLightfv(GL_LIGHT1 + k, GL_DIFFUSE, lampD);
        glLightfv(GL_LIGHT1 + k, GL_SPECULAR, lampD);
        glLightf(GL_LIGHT1 + k, GL_CONSTANT_ATTENUATION, 1.0f);
        glLightf(GL_LIGHT1 + k, GL_LINEAR_ATTENUATION, 0.02f);
        glLightf(GL_LIGHT1 + k, GL_QUADRATIC_ATTENUATION, 0.006f);
    }
    glEnable(GL_COLOR_MATERIAL);
    glColorMaterial(GL_FRONT_AND_BACK, GL_AMBIENT_AND_DIFFUSE);
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 30.0f);

    glEnable(GL_FOG);
    glFogi(GL_FOG_MODE, GL_EXP2);
    glFogfv(GL_FOG_COLOR, fogC);
    glFogf(GL_FOG_DENSITY, 0.0045f);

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
    audioInit();
    glutIgnoreKeyRepeat(1);
    glutDisplayFunc(display);
    glutReshapeFunc(reshape);
    glutKeyboardFunc(keyboard);
    glutKeyboardUpFunc(keyboardUp);
    glutSpecialFunc(special);
    glutSpecialUpFunc(specialUp);
    glutMouseFunc(mouse);
    glutMotionFunc(motion);
    glutMouseWheelFunc(wheel);
    glutTimerFunc(16, tick, 0);
    glutMainLoop();
    return 0;
}