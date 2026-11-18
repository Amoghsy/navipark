/*
 * ============================================================================
 *  NaviPark v3 - 3D Smart Parking System (C / OpenGL / freeglut)
 * ============================================================================
 *
 *  BUILD (MSYS2 UCRT64 / Windows):
 *    pacman -S mingw-w64-ucrt-x86_64-freeglut
 *    gcc navipark.c -o navipark.exe -lfreeglut -lopengl32 -lglu32 -lwinmm -lm
 *
 *  BUILD (Linux, no sound):
 *    gcc navipark.c -o navipark -lGL -lGLU -lglut -lm
 *
 *  WHAT'S NEW IN v3
 *    * DRIVER'S-SEAT VIEW: press UP to create a car and you are sitting inside
 *      it (dashboard, steering wheel that turns, A-pillars, working rear-view
 *      mirror, windscreen navigation display).  Drag the mouse to look around.
 *    * VEHICLE TYPES: Hatchback, Sedan, SUV, Electric Car, Accessible Car, Van.
 *      Each has its own body, size, collision box, top speed and handling.
 *    * DYNAMIC SLOT ALLOTMENT: the system picks the slot from the vehicle type
 *      (EV -> charging bay, accessible -> accessible bay, others -> standard),
 *      nearest by driving distance, with extra elbow room for big vehicles.
 *      The slot is reserved for you while you drive.
 *    * VOICE GUIDANCE: spoken turn-by-turn directions to the allotted slot,
 *      parking assistance, warnings.  Captions are always shown on screen.
 *
 *  CONTROLS
 *   Creating cars (any time):
 *     V : next vehicle type     1-6 : pick type directly     K : colour
 *   No car being driven:
 *     LEFT / RIGHT : select a parking slot       PGUP / PGDN : jump a row
 *     UP           : create a car of the chosen type at the gate -> DRIVER VIEW
 *     DOWN         : remove the car parked in the selected slot (valet exit)
 *     A            : auto-valet - a car of the chosen type parks itself
 *   While driving your car:
 *     UP / DOWN    : accelerate / brake and reverse
 *     LEFT / RIGHT : steer
 *     SPACE        : handbrake            H : horn
 *     T            : ask for a different slot of the right type
 *     C            : camera (overview / follow / chase / DRIVER)
 *     X            : cancel / remove your car
 *     Park fully inside the lines of YOUR allotted (or any permitted free)
 *     slot and stop - the system settles the car and gives a parking score.
 *   Always: mouse drag = orbit / look around, wheel = zoom, R reset camera,
 *           G voice on/off, E emergency, M sound mute, P screenshot, ESC quit.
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
#include <ctype.h>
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

/* ============================================================================
 *  fillBuffer
 *  Procedural Software Audio Synthesizer:
 *  Fills the audio stream buffer mathematically at runtime without sound files.
 *  Generates engine harmonics (pitch/rumble scaled to speed), pulsed reverse
 *  beeps, emergency sirens, and mixes up to 10 simultaneous one-shot SFX voices.
 * ============================================================================ */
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

/* ============================================================================
 *  sfx
 *  One-Shot Sound Effect Dispatcher:
 *  Finds an available voice slot in the synthesizer pool (or steals the oldest)
 *  and triggers mathematical procedural sound playback (horns, chimes, gate motors).
 * ============================================================================ */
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
/* ============================================================================
 *  sfx
 *  One-Shot Sound Effect Dispatcher:
 *  Finds an available voice slot in the synthesizer pool (or steals the oldest)
 *  and triggers mathematical procedural sound playback (horns, chimes, gate motors).
 * ============================================================================ */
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

/* ---- vehicle catalogue -------------------------------------------------- */
enum { VT_HATCH = 0, VT_SEDAN, VT_SUV, VT_EV, VT_ACCV, VT_VAN, VT_COUNT };
typedef struct {
    const char *name;   /* shown on the HUD                                    */
    const char *say;    /* spoken name                                         */
    float sw, sl, sh;   /* body scale: width, length, height                   */
    float wheel;        /* wheel radius scale                                  */
    float vmax, accel;  /* top speed (units/s) and throttle acceleration       */
    int zone;           /* slot zone this vehicle is allotted first            */
    int big;            /* large vehicle: prefers slots with free neighbours   */
} VType;
static const VType VT[VT_COUNT] = {
    {"Hatchback",      "hatchback",      0.92f, 0.88f, 0.98f, 0.92f, 9.5f,  8.5f, T_STD, 0},
    {"Sedan",          "sedan",          1.00f, 1.00f, 1.00f, 1.00f, 9.5f,  8.5f, T_STD, 0},
    {"SUV",            "S U V",          1.08f, 1.06f, 1.18f, 1.15f, 9.0f,  7.5f, T_STD, 1},
    {"Electric Car",   "electric car",   1.00f, 1.00f, 0.97f, 1.00f, 10.0f, 10.0f, T_EV, 0},
    {"Accessible Car", "accessible car", 1.00f, 1.00f, 1.06f, 1.00f, 8.0f,  7.5f, T_ACC, 0},
    {"Van",            "van",            1.10f, 1.16f, 1.32f, 1.15f, 8.5f,  6.5f, T_STD, 1}};
static const char *COLOR_NAMES[8] = {"Red", "Blue", "White", "Black", "Yellow", "Silver", "Green", "Purple"};

typedef struct { float x, z; } Pt;

typedef struct {
    int active, state, slot, cur, nwp, braking, reversing, vt;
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
static char msg[200] = "Welcome to NaviPark!  V = choose vehicle   UP = new car (driver view)   A = auto-valet";
static float msgTimer = 7.0f;
static char hint[120] = "";

/* v3 state: vehicle chooser, driver view, navigation */
static int nextVT = VT_SEDAN, nextColor = -1;      /* what UP / A will create        */
static float headYaw = 0, headPitch = 0, bbYaw = 0; /* driver head look, billboards  */
static int hideCar = -1;                            /* car not drawn in driver view  */
static unsigned char navFlags[MAXWP];
static int navDir = 0, navFinal = 0, lastHint = 0, navIdx = 0;
static float navDist = 0, navWrongT = 0, navCool = 0, speedCool = 0;
static char navText[80] = "", navSub[120] = "";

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
static void slotSay(int s, char *out) { sprintf(out, "%c %d", 'A' + s / COLS, s % COLS + 1); }
static const char *zoneSay(int t) { return t == T_EV ? "the E V charging zone" : (t == T_ACC ? "the accessible zone" : "the standard zone"); }
static float carHW(const Car *c) { return CAR_HW * VT[c->vt].sw; }
static float carHL(const Car *c) { return CAR_HL * VT[c->vt].sl; }
/* a standard slot takes anyone of the right size; EV / accessible bays are restricted */
static int slotAllowed(int vt, int s) { int z = slotTypeOf(s); return z == T_STD || z == VT[vt].zone; }

static float angDiff(float a, float b) {
    float d = fmodf(b - a, 360.0f);
    if (d > 180.0f) d -= 360.0f;
    if (d < -180.0f) d += 360.0f;
    return d;
}

/* ============================ VOICE GUIDANCE ============================== */
/* Windows: one hidden PowerShell process owns the system speech synthesizer
   (System.Speech) and reads phrases from a pipe - no files, no extra libs.
   Linux / macOS: espeak-ng / espeak / spd-say / say if installed.
   If no speech engine is found the captions still appear on screen.        */
static int voiceOn = 1, voiceOk = 0;
static float voiceBusy = 0, voiceShownT = 0;
static char voicePending[160] = "", voiceShown[160] = "";

#ifdef _WIN32
static HANDLE vPipe = NULL, vProc = NULL;
static void voiceShutdown(void) {
    if (vPipe) { CloseHandle(vPipe); vPipe = NULL; }
    if (vProc) { TerminateProcess(vProc, 0); CloseHandle(vProc); vProc = NULL; }
}
static void voiceInit(void) {
    SECURITY_ATTRIBUTES sa;
    HANDLE rd = NULL, wr = NULL, nul;
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    char cmd[] = "powershell.exe -NoProfile -NonInteractive -Command \"Add-Type -AssemblyName System.Speech; "
                 "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; $s.Rate = 1; "
                 "while (($l = [Console]::In.ReadLine()) -ne $null) { "
                 "if ($l.StartsWith('!')) { $s.SpeakAsyncCancelAll(); $l = $l.Substring(1) }; "
                 "if ($l.Length -gt 0) { [void]$s.SpeakAsync($l) } }\"";
    memset(&sa, 0, sizeof(sa));
    sa.nLength = sizeof(sa); sa.bInheritHandle = TRUE;
    if (!CreatePipe(&rd, &wr, &sa, 0)) return;
    SetHandleInformation(wr, HANDLE_FLAG_INHERIT, 0);
    nul = CreateFileA("NUL", GENERIC_WRITE, FILE_SHARE_WRITE | FILE_SHARE_READ, &sa, OPEN_EXISTING, 0, NULL);
    memset(&si, 0, sizeof(si));
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES | STARTF_USESHOWWINDOW;
    si.wShowWindow = SW_HIDE;
    si.hStdInput = rd; si.hStdOutput = nul; si.hStdError = nul;
    memset(&pi, 0, sizeof(pi));
    if (CreateProcessA(NULL, cmd, NULL, NULL, TRUE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) {
        vPipe = wr; vProc = pi.hProcess;
        CloseHandle(pi.hThread);
        voiceOk = 1;
        atexit(voiceShutdown);
    } else CloseHandle(wr);
    CloseHandle(rd);
    if (nul != INVALID_HANDLE_VALUE) CloseHandle(nul);
}
static void voiceOut(const char *t, int interrupt) {
    char buf[260];
    DWORD n, w;
    if (!vPipe) return;
    n = (DWORD)snprintf(buf, sizeof(buf), "%s%s\n", interrupt ? "!" : "", t);
    if (!WriteFile(vPipe, buf, n, &w, NULL)) voiceOk = 0;
}
#else
static void voiceInit(void) { voiceOk = 1; }
static void voiceOut(const char *t, int interrupt) {
    char clean[200], cmd[700];
    int i, n = 0;
    (void)interrupt;
    for (i = 0; t[i] && n < 190; i++) clean[n++] = (isalnum((unsigned char)t[i]) || t[i] == ' ' || t[i] == '.' || t[i] == ',') ? t[i] : ' ';
    clean[n] = 0;
    if (!n) return;
#ifdef __APPLE__
    snprintf(cmd, sizeof(cmd), "say \"%s\" >/dev/null 2>&1 &", clean);
#else
    snprintf(cmd, sizeof(cmd), "(espeak-ng -s 150 \"%s\" || espeak -s 150 \"%s\" || spd-say \"%s\") >/dev/null 2>&1 &", clean, clean, clean);
#endif
    if (system(cmd)) { /* ignore: no speech engine installed */ }
}
#endif

static void speakNow(const char *t, int urgent) {
    strncpy(voiceShown, t, sizeof(voiceShown) - 1);
    voiceShown[sizeof(voiceShown) - 1] = 0;
    voiceShownT = 4.0f + 0.05f * (float)strlen(t);
    voiceBusy = 0.4f + 0.075f * (float)strlen(t);
    if (voiceOk) voiceOut(t, urgent);
}
/* ============================================================================
 *  voiceSay
 *  Spoken Voice Guidance & Caption Queue Manager:
 *  Dispatches voice instructions via text-to-speech engine. Urgent phrases
 *  (wrong way, crash alerts, immediate turn commands) immediately preempt
 *  playback; informational guidance waits for speech cooldown.
 * ============================================================================ */
static void voiceSay(const char *t, int urgent) {
    if (!voiceOn) return;
    if (urgent || voiceBusy <= 0.0f) { speakNow(t, urgent); voicePending[0] = 0; }
    else { strncpy(voicePending, t, sizeof(voicePending) - 1); voicePending[sizeof(voicePending) - 1] = 0; }
}
static void voiceUpdate(float dt) {
    voiceBusy -= dt;
    if (voiceShownT > 0) voiceShownT -= dt;
    if (voiceBusy <= 0.0f && voicePending[0]) { speakNow(voicePending, 0); voicePending[0] = 0; }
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
/* ============================================================================
 *  buildInbound
 *  Route Waypoint Generator:
 *  Computes the sequence of navigation waypoints from the facility entrance gate,
 *  traversing the appropriate driving lanes and cross-aisles, directly into the
 *  target parking bay. Returns total waypoint count.
 * ============================================================================ */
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

/* ---- dynamic slot allotment --------------------------------------------- */
static int busyNeighbours(int s) {
    int c = s % COLS, n = 0;
    if (c > 0 && slotState[s - 1] != SLOT_FREE) n++;
    if (c < COLS - 1 && slotState[s + 1] != SLOT_FREE) n++;
    return n;
}

/* ============================================================================
 *  allocateSlot
 *  Dynamic Slot Allocation Engine:
 *  Dynamically allots the optimal parking slot tailored to vehicle classification:
 *    - Electric Vehicles (EV) -> Dedicated EV Charging Bays (Row C)
 *    - Accessible Vehicles    -> Dedicated Wheelchair Accessible Bays (Row C)
 *    - Standard/SUV/Hatchback -> Standard parking bays (Rows A & B)
 *  Minimizes total route distance and applies neighbor clearance penalties for
 *  large vehicles (SUVs, Vans) to ensure generous door-opening space.
 *  Handles automatic fallback to standard bays if specialized bays are full.
 * ============================================================================ */
static int allocateSlot(int vt, int *fellBack) {
    int pass, s, best = -1;
    if (fellBack) *fellBack = 0;
    for (pass = 0; pass < 2; pass++) {
        int zone = (pass == 0) ? VT[vt].zone : T_STD;
        float bd = 1e9f;
        if (pass == 1 && VT[vt].zone == T_STD) break;
        for (s = 0; s < NSLOT; s++) {
            float d;
            if (slotState[s] != SLOT_FREE || slotTypeOf(s) != zone) continue;
            d = routeLength(s);
            if (VT[vt].big) d += 6.0f * (float)busyNeighbours(s);
            if (d < bd) { bd = d; best = s; }
        }
        if (best >= 0) { if (fellBack) *fellBack = pass; return best; }
    }
    return -1;
}

static void reserveFor(int s, int ci) { slotState[s] = SLOT_RESERVED; slotCar[s] = ci; }

/* give back the slot being held for the car the player drives */
static void releaseTarget(void) {
    if (playerTarget >= 0 && playerIdx >= 0 && slotState[playerTarget] == SLOT_RESERVED && slotCar[playerTarget] == playerIdx) {
        slotState[playerTarget] = SLOT_FREE;
        slotCar[playerTarget] = -1;
    }
    playerTarget = -1;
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

/* ============================================================================
 *  obbOverlap
 *  2D Oriented Bounding Box (OBB) Intersection Test:
 *  Utilizes the Separating Axis Theorem (SAT) across the 4 edge normals of two
 *  oriented boxes to evaluate 2D geometrical collision between vehicles.
 * ============================================================================ */
static int obbOverlap(float ax, float az, float ah, float ahw, float ahl, float bx, float bz, float bh, float bhw, float bhl) {
    float ca[8][2], cb[8][2], axes[4][2];
    int i, k;
    carCorners(ax, az, ah, ahw, ahl, ca);
    carCorners(bx, bz, bh, bhw, bhl, cb);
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

/* ============================================================================
 *  collidesAt
 *  Collision & Boundary Validator:
 *  Verifies whether placing a vehicle at position (x, z) with heading h would
 *  penetrate drivable facility bounds or strike other vehicles. Returns 1 on hit
 *  and populates contact point (cx, cz) for impact particle effects and audio.
 * ============================================================================ */
static int collidesAt(int self, float x, float z, float h, float *cx, float *cz) {
    float pts[8][2];
    int i;
    carCorners(x, z, h, carHW(&cars[self]), carHL(&cars[self]), pts);
    for (i = 0; i < 8; i++)
        if (!inDriveable(pts[i][0], pts[i][1])) { *cx = pts[i][0]; *cz = pts[i][1]; return 1; }
    for (i = 0; i < MAXCARS; i++) {
        float dx, dz;
        if (i == self || !cars[i].active) continue;
        dx = cars[i].x - x; dz = cars[i].z - z;
        if (dx * dx + dz * dz > 25.0f) continue;
        if (obbOverlap(x, z, h, carHW(&cars[self]), carHL(&cars[self]), cars[i].x, cars[i].z, cars[i].h, carHW(&cars[i]), carHL(&cars[i]))) { *cx = (x + cars[i].x) / 2; *cz = (z + cars[i].z) / 2; return 1; }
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
            carCorners(c->x, c->z, c->h, carHW(c) + 0.02f, carHL(c) + 0.02f, pts);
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

static void pickColor(Car *c, int k) {
    if (k < 0 || k > 7) k = rand() % 8;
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

/* index of the route waypoint the car should head for next (nearest route segment) */
static int routeIndexFor(const Car *c, int target) {
    Pt p[MAXWP];
    int n = buildInbound(target, p), i, best = 0;
    float bd = 1e9f, px = ENTRY_X, pz = SPAWN_Z;
    for (i = 0; i < n; i++) {
        float ax = px, az = pz, bx = p[i].x, bz = p[i].z;
        float dx = bx - ax, dz = bz - az, L2 = dx * dx + dz * dz, t = 0, qx, qz, d;
        if (L2 > 1e-6f) t = clampf(((c->x - ax) * dx + (c->z - az) * dz) / L2, 0.0f, 1.0f);
        qx = ax + dx * t - c->x; qz = az + dz * t - c->z;
        d = qx * qx + qz * qz;
        if (d < bd) { bd = d; best = i; }
        px = bx; pz = bz;
    }
    return best;
}

static void resetNav(void) {
    memset(navFlags, 0, sizeof(navFlags));
    navWrongT = 0; navCool = 0; speedCool = 4.0f; lastHint = 0;
    navText[0] = 0; navSub[0] = 0; navFinal = 0; navDir = 0; navIdx = 0;
}

/* ============================================================================
 *  spawnPlayer
 *  Player Vehicle Instantiation & Drive Initialization:
 *  Spawns a new car of the selected class at the facility entrance, queries
 *  dynamic slot allocation, marks the allotted bay as RESERVED, initializes
 *  turn-by-turn navigation, switches camera into the First-Person Driver Cockpit,
 *  and speaks the initial vocal welcome & slot guidance.
 * ============================================================================ */
static void spawnPlayer(void) {
    int ci, t, fb = 0;
    char nm[8], sp[12], line[200];
    Car *c;
    if (playerIdx >= 0) return;
    if (emergency) { setMsg("Emergency mode active - entry gate is closed."); sfx(SFX_FAIL); return; }
    if (entryBlocked()) { setMsg("Entry gate busy - wait for the previous car to move on."); sfx(SFX_FAIL); return; }
    ci = freeCarIndex();
    if (ci < 0) return;
    t = allocateSlot(nextVT, &fb);
    if (t < 0) {
        setMsg("PARKING FULL - no suitable slot for a %s.", VT[nextVT].name);
        sprintf(line, "Sorry, no suitable slot is free for a %s.", VT[nextVT].say);
        voiceSay(line, 1);
        sfx(SFX_FAIL);
        return;
    }
    c = &cars[ci];
    memset(c, 0, sizeof(*c));
    c->active = 1; c->state = CAR_DRIVING; c->slot = -1; c->vt = nextVT;
    c->x = ENTRY_X; c->z = SPAWN_Z + 0.5f; c->h = 180.0f;
    pickColor(c, nextColor);
    playerIdx = ci; playerTarget = t; playerRoute = 0;
    reserveFor(t, ci);                       /* the allotted slot is held for you */
    resetNav();
    camMode = 3; headYaw = headPitch = 0;    /* sit in the driver's seat          */
    slotName(t, nm); slotSay(t, sp);
    sfx(SFX_CHIME);
    addRing(ENTRY_X, SPAWN_Z, 0.3f, 0.8f, 1.0f);
    setMsg("%s ready - allotted slot %s (%s)%s.  UP/DOWN gas/brake, LEFT/RIGHT steer, C camera.", VT[c->vt].name, nm,
           typeName(slotTypeOf(t)), fb ? ", preferred bays full" : "");
    sprintf(line, "Vehicle type, %s. Allotted slot, %s, in %s.%s Follow the green path.",
            VT[c->vt].say, sp, zoneSay(slotTypeOf(t)), fb ? " Preferred bays are full, so a standard bay was assigned." : "");
    voiceSay(line, 1);
}

/* ============================================================================
 *  valetPark
 *  Automated Self-Parking (Valet) Dispatcher:
 *  Spawns an autonomous vehicle at the gate, dynamically assigns an appropriate
 *  parking bay, builds waypoint route, and transitions vehicle state to CAR_ARRIVING
 *  to let the AI drive and park itself into the allotted bay.
 * ============================================================================ */
static void valetPark(void) {
    char nm[8];
    int target, ci, fb = 0;
    Car *c;
    if (emergency) { setMsg("Emergency mode active - entry gate is closed."); sfx(SFX_FAIL); return; }
    if (entryBlocked()) { setMsg("Entry gate busy - wait for the previous car to move on."); sfx(SFX_FAIL); return; }
    ci = freeCarIndex();
    if (ci < 0) return;
    target = allocateSlot(nextVT, &fb);
    if (target < 0) { setMsg("PARKING FULL - no suitable slot for a %s.", VT[nextVT].name); sfx(SFX_FAIL); return; }
    c = &cars[ci];
    memset(c, 0, sizeof(*c));
    c->active = 1; c->state = CAR_ARRIVING; c->slot = target; c->vt = nextVT;
    c->x = ENTRY_X; c->z = SPAWN_Z; c->h = 180.0f;
    pickColor(c, nextColor);
    c->nwp = buildInbound(target, c->wp);
    reserveFor(target, ci);
    slotName(target, nm);
    sfx(SFX_CHIME);
    setMsg("Auto-valet: %s heading to slot %s (%s)%s.", VT[c->vt].name, nm, typeName(slotTypeOf(target)), fb ? ", preferred bays full" : "");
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
    releaseTarget();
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
    voiceSay(emergency ? "Emergency. Entry is closed. Please proceed calmly to the nearest exit."
                       : "Emergency cleared. Normal operation resumed.", 1);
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

/* ============================================================================
 *  finishParking
 *  Parking Settlement & Scoring Engine:
 *  Locks vehicle into the completed parked state, computes precision score
 *  (40-100 pts) based on linear center offset and heading angle alignment error,
 *  triggers celebratory particle burst and chime, announces vocal confirmation,
 *  and returns camera to overview mode.
 * ============================================================================ */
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
    if (playerTarget >= 0 && playerTarget != s) releaseTarget();   /* parked somewhere else: free the allotted slot */
    playerTarget = -1;
    c->state = CAR_PARKED; c->slot = s;
    slotState[s] = SLOT_OCCUPIED; slotCar[s] = (int)(c - cars);
    playerIdx = -1; camMode = 0;
    slotName(s, nm);
    rate = score >= 90 ? "PERFECT" : (score >= 75 ? "GREAT" : (score >= 60 ? "GOOD" : "PARKED"));
    setMsg("%s parking in slot %s (%s)!  Score: %d / 100", rate, nm, typeName(slotTypeOf(s)), (int)score);
    {
        char sp[12], line[200];
        slotSay(s, sp);
        sprintf(line, "Parked in slot %s. Parking score, %d out of 100.%s", sp, (int)score,
                (slotTypeOf(s) == T_EV && c->vt == VT_EV) ? " Charging has started." : "");
        voiceSay(line, 1);
    }
    sfx(SFX_PARK);
    addRing(c->x, c->z, 0.2f, 1.0f, 0.4f);
    addRing(c->x, c->z, 1.0f, 0.9f, 0.3f);
    burst(c->x, c->z, 70, 0.3f, 1.0f, 0.5f, 4.5f);
    burst(c->x, c->z, 40, 1.0f, 0.9f, 0.3f, 5.5f);
}

/* ============================================================================
 *  navUpdate
 *  Turn-by-Turn GPS Navigation & Voice Engine:
 *  Analyzes route geometry relative to player vehicle position. Advances
 *  active waypoint segment, calculates remaining distance, triggers turn
 *  direction icons (left/right/straight/park), detects wrong-way driving,
 *  and speaks anticipatory and immediate vocal driving instructions.
 * ============================================================================ */
static void navUpdate(Car *c, float dt) {
    Pt p[MAXWP];
    int n, i;
    float dx, dz, d, want;
    char sp[12], line[200];
    const char *side;
    navCool -= dt; speedCool -= dt;
    if (playerTarget < 0) return;
    n = buildInbound(playerTarget, p);
    /* the instruction only advances once the car has driven past the corner */
    while (navIdx < n - 1) {
        float qx = (navIdx == 0) ? ENTRY_X : p[navIdx - 1].x, qz = (navIdx == 0) ? SPAWN_Z : p[navIdx - 1].z;
        float ix = p[navIdx].x - qx, iz = p[navIdx].z - qz, il = sqrtf(ix * ix + iz * iz);
        if (il > 1e-3f && ((c->x - p[navIdx].x) * ix + (c->z - p[navIdx].z) * iz) / il > -1.5f) navIdx++; else break;
    }
    i = navIdx;
    dx = p[i].x - c->x; dz = p[i].z - c->z;
    d = sqrtf(dx * dx + dz * dz);
    navDist = d;
    slotSay(playerTarget, sp);

    /* wrong-way detection */
    want = DEG(atan2f(dx, dz));
    if (c->v > 1.5f && fabsf(angDiff(c->h, want)) > 115.0f) navWrongT += dt; else navWrongT = fmaxf(0.0f, navWrongT - dt);
    if (navWrongT > 1.6f && navCool <= 0.0f) {
        voiceSay("You are heading the wrong way. Please turn around and follow the green path.", 1);
        navWrongT = 0; navCool = 8.0f;
    }
    if (c->v > VT[c->vt].vmax * 0.82f && speedCool <= 0.0f) {
        voiceSay("Please reduce your speed.", 0);
        speedCool = 14.0f;
    }

    if (i == n - 1) {                       /* last leg: into the slot itself */
        navFinal = 1; navDir = 0;
        sprintf(navText, "PARK IN SLOT %c%d", 'A' + playerTarget / COLS, playerTarget % COLS + 1);
        sprintf(navSub, "Stay inside the lines, then stop");
        if (!(navFlags[i] & 1) && d < 9.0f) {
            navFlags[i] |= 1;
            sprintf(line, "Your slot, %s, is just ahead. Slow down and park between the lines.", sp);
            voiceSay(line, 0);
        }
        return;
    }
    navFinal = 0;
    {   /* turn at waypoint i: compare incoming and outgoing direction */
        float px = (i == 0) ? ENTRY_X : p[i - 1].x, pz = (i == 0) ? SPAWN_Z : p[i - 1].z;
        float ix = p[i].x - px, iz = p[i].z - pz, ox = p[i + 1].x - p[i].x, oz = p[i + 1].z - p[i].z;
        float ang = DEG(atan2f(iz * ox - ix * oz, ix * ox + iz * oz));   /* + = left, - = right */
        int last = (i == n - 2), meters = ((int)(d / 5.0f + 0.5f)) * 5;
        if (meters < 5) meters = 5;
        navDir = (ang > 25.0f) ? 1 : (ang < -25.0f ? -1 : 0);
        side = navDir > 0 ? "left" : (navDir < 0 ? "right" : "straight");
        if (navDir == 0) sprintf(navText, "CONTINUE STRAIGHT");
        else sprintf(navText, last ? "TURN %s INTO SLOT" : "TURN %s", navDir > 0 ? "LEFT" : "RIGHT");
        sprintf(navSub, "Slot %c%d  |  %s", 'A' + playerTarget / COLS, playerTarget % COLS + 1,
                last ? "your bay is on the " : "follow the green path");
        if (last) { strcat(navSub, navDir > 0 ? "left" : "right"); }
        if (navDir != 0) {
            if (!(navFlags[i] & 1) && d < 26.0f) {
                navFlags[i] |= 1;
                if (last) {
                    int bays = (int)(d / SLOT_PITCH + 0.5f);
                    if (bays <= 1) sprintf(line, "Slot %s is the next bay on your %s. Turn %s into the slot.", sp, side, side);
                    else sprintf(line, "Slot %s is %d bays ahead on your %s. Turn %s into the slot.", sp, bays, side, side);
                } else sprintf(line, "In %d meters, turn %s.", meters, side);
                voiceSay(line, 0);
            }
            if (!(navFlags[i] & 2) && d < 7.0f) {
                navFlags[i] |= 2;
                sprintf(line, "Turn %s now.", side);
                voiceSay(line, 1);
            }
        }
    }
}

/* ============================================================================
 *  updatePlayer
 *  Player Vehicle Physics & Control Simulation:
 *  Processes user inputs (acceleration, braking, handbrake, progressive steering).
 *  Computes kinematic bicycle model motion, executes collision detection and
 *  elastic collision rebound, manages tire/exhaust particles, and performs
 *  continuous parking boundary alignment checks.
 * ============================================================================ */
static void updatePlayer(float dt) {
    Car *c;
    float a = 0, tgt, rate, nh, nx, nz, cx, cz;
    int s, full, i, code;
    char nm[8];
    if (playerIdx < 0) return;
    c = &cars[playerIdx];
    c->braking = 0;

    if (keyU && !keyD) { if (c->v < -0.2f) { a = 16.0f; c->braking = 1; } else a = VT[c->vt].accel; }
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
    c->v = clampf(c->v + a * dt, -3.6f, VT[c->vt].vmax);
    c->reversing = (c->v < -0.15f);

    tgt = ((keyL ? 1.0f : 0.0f) - (keyR ? 1.0f : 0.0f)) * 34.0f / (1.0f + fabsf(c->v) * 0.09f);
    rate = (tgt == 0.0f) ? 150.0f : 110.0f;
    if (c->steer < tgt) { c->steer += rate * dt; if (c->steer > tgt) c->steer = tgt; }
    else if (c->steer > tgt) { c->steer -= rate * dt; if (c->steer < tgt) c->steer = tgt; }

    if (c->state == CAR_DRIVING) {
        nh = c->h + DEG(c->v / (2.6f * VT[c->vt].sl) * tanf(RAD(c->steer))) * dt;
        nx = c->x + sinf(RAD((c->h + nh) / 2)) * c->v * dt;
        nz = c->z + cosf(RAD((c->h + nh) / 2)) * c->v * dt;
        if (!collidesAt(playerIdx, c->x, c->z, c->h, &cx, &cz) && collidesAt(playerIdx, nx, nz, nh, &cx, &cz)) {
            if (fabsf(c->v) > 1.5f && crashCool <= 0) {
                sfx(SFX_CRASH);
                burst(cx, cz, 30, 1.0f, 0.7f, 0.2f, 4.0f);
                crashCool = 0.5f; flashAlpha = 0.35f;
                setMsg("CRASH! Watch the walls and other cars.");
                voiceSay("Careful. Collision.", 0);
            }
            c->v = (fabsf(c->v) > 1.5f) ? -c->v * 0.2f : 0.0f;
        } else {
            c->x = nx; c->z = nz; c->h = nh;
            if (c->h > 180.0f) c->h -= 360.0f;
            if (c->h < -180.0f) c->h += 360.0f;
        }
        /* exhaust and tyre smoke (electric cars have no exhaust) */
        smokeT -= dt;
        if (smokeT <= 0) {
            smokeT = 0.07f;
            if ((keyU || fabsf(c->v) > 0.5f) && c->vt != VT_EV)
                emitP(1, c->x - sinf(RAD(c->h)) * 2.1f * VT[c->vt].sl, 0.35f, c->z - cosf(RAD(c->h)) * 2.1f * VT[c->vt].sl, rnd(-0.2f, 0.2f), rnd(0.4f, 0.9f), rnd(-0.2f, 0.2f), 0.9f, 0.25f, 0.55f, 0.55f, 0.6f);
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
        navUpdate(c, dt);

        /* parking detection */
        s = slotUnderCar(c, &full);
        playerSlotUnder = s;
        playerAligned = 0;
        hint[0] = 0;
        code = 0;
        if (s >= 0) {
            int mine = (slotState[s] == SLOT_RESERVED && slotCar[s] == playerIdx);
            slotName(s, nm);
            if (slotState[s] != SLOT_FREE && !mine) { sprintf(hint, "Slot %s is not free", nm); c->parkTimer = 0; }
            else if (!slotAllowed(c->vt, s)) {
                sprintf(hint, "Slot %s is reserved for %s", nm, slotTypeOf(s) == T_EV ? "electric vehicles" : "accessible permit holders");
                c->parkTimer = 0; code = 2;
            }
            else if (!full) { sprintf(hint, "Over slot %s - move fully inside the lines", nm); c->parkTimer = 0; code = (s == playerTarget) ? 3 : 0; }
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
                    code = 5;
                    if (c->parkTimer > 0.9f) { finishParking(c, s); code = lastHint; }
                } else { c->parkTimer = 0; sprintf(hint, "Aligned in slot %s - stop the car", nm); code = 4; }
            }
        } else c->parkTimer = 0;
        if (code != lastHint) {
            lastHint = code;
            if (code == 2) voiceSay(slotTypeOf(s) == T_EV ? "This bay is reserved for electric vehicles." : "This bay is reserved for accessible permit holders.", 1);
            else if (code == 3) voiceSay("Almost there. Move fully inside the lines.", 0);
            else if (code == 4) voiceSay("Good. Now stop the car.", 0);
            else if (code == 5) voiceSay("Hold still.", 0);
        }

        /* left the facility? */
        if (playerIdx >= 0 && c->state == CAR_DRIVING && c->z > 30.0f) {
            removePlayerCar("You left the parking facility - car removed.");
        }
    }
}

static void prefillCars(void) {
    static const int mix[5] = {VT_HATCH, VT_SEDAN, VT_SEDAN, VT_SUV, VT_VAN};
    int k;
    for (k = 0; k < PREFILL; k++) {
        int s, ci, z;
        do { s = rand() % NSLOT; } while (slotState[s] != SLOT_FREE);
        ci = freeCarIndex();
        memset(&cars[ci], 0, sizeof(Car));
        z = slotTypeOf(s);
        cars[ci].active = 1; cars[ci].state = CAR_PARKED; cars[ci].slot = s;
        cars[ci].vt = (z == T_EV) ? VT_EV : (z == T_ACC ? VT_ACCV : mix[rand() % 5]);
        cars[ci].x = slotX(s); cars[ci].z = slotZ(s); cars[ci].h = slotHeading(s);
        pickColor(&cars[ci], -1);
        slotState[s] = SLOT_OCCUPIED; slotCar[s] = ci;
    }
}

static void updateCamera(float dt) {
    float tx = -2.5f, tz = 3.5f, R, k = 1.0f - expf(-6.0f * dt);
    Car *p = (playerIdx >= 0) ? &cars[playerIdx] : NULL;
    if (!p) camMode = 0;
    R = camRMode[camMode < 3 ? camMode : 2];
    if (p && camMode > 0) { tx = p->x; tz = p->z; }
    if (!dragging) { float r = expf(-3.5f * dt); headYaw *= r; headPitch *= r; }   /* head re-centres */
    camTX += (tx - camTX) * k; camTZ += (tz - camTZ) * k; camRCur += (R - camRCur) * k;
    if (p && camMode == 2) {
        camYaw += angDiff(camYaw, p->h + 180.0f) * k;
        camPitch += (30.0f - camPitch) * k;
    }
    if (camYaw > 180.0f) camYaw -= 360.0f;
    if (camYaw < -180.0f) camYaw += 360.0f;
}

/* ============================================================================
 *  simStep
 *  Master Simulation Update Loop:
 *  Advances world delta-time, voice guidance timers, AI vehicle trajectories,
 *  automated gate barrier servo angles, particle physics, camera smoothing,
 *  and real-time sound engine parameters (engine RPM, reverse beepers, sirens).
 * ============================================================================ */
static void simStep(float dt) {
    int i, g, anyMoving = 0, anyRev = 0;
    float engLevel = 0, engSpeed = 0;
    animTime += dt;
    voiceUpdate(dt);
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
        engLevel = (cars[playerIdx].vt == VT_EV ? 0.20f : 0.45f) + 0.45f * (keyU ? 1.0f : 0.0f);
        engSpeed = fabsf(cars[playerIdx].v) / VT[cars[playerIdx].vt].vmax;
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
    float yaw = RAD(bbYaw), rx = cosf(yaw), rz = -sinf(yaw);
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

/* cabin shape per vehicle: base rear z, base front z, roof rear z, roof front z, roof y, roof half-width */
static const float CABIN[VT_COUNT][6] = {
    {-1.15f, 0.85f, -1.05f, 0.35f, 1.38f, 0.70f},   /* hatchback: long roof, short tail   */
    {-1.15f, 0.85f, -0.85f, 0.25f, 1.38f, 0.68f},   /* sedan                              */
    {-1.45f, 0.75f, -1.35f, 0.45f, 1.42f, 0.74f},   /* SUV: boxy, upright glass           */
    {-1.20f, 0.95f, -0.80f, 0.45f, 1.36f, 0.66f},   /* EV: long sloping glasshouse        */
    {-1.35f, 0.80f, -1.25f, 0.50f, 1.45f, 0.72f},   /* accessible: tall roof              */
    {-1.75f, 1.00f, -1.70f, 0.85f, 1.50f, 0.80f}};  /* van: cab-forward box               */

/* ============================================================================
 *  drawCar
 *  Procedural 3D Vehicle Renderer:
 *  Renders customized 3D meshes for each of the 6 vehicle classes (hatchback,
 *  sedan, SUV, EV, accessible vehicle, van). Renders distinct cabin proportions,
 *  roof racks, EV light signatures/ports, accessibility badges, steering-linked
 *  front wheels, and dynamic brake/reverse lights.
 * ============================================================================ */
static void drawCar(const Car *c) {
    const VType *vt = &VT[c->vt];
    const float *cb = CABIN[c->vt];
    float B0[3] = {-0.82f, 0.85f, cb[0]}, B1[3] = {0.82f, 0.85f, cb[0]}, B2[3] = {0.82f, 0.85f, cb[1]}, B3[3] = {-0.82f, 0.85f, cb[1]};
    float T0[3] = {-cb[5], cb[4], cb[2]}, T1[3] = {cb[5], cb[4], cb[2]}, T2[3] = {cb[5], cb[4], cb[3]}, T3[3] = {-cb[5], cb[4], cb[3]};
    float hoodF = cb[1] - 0.45f, deckE = cb[0] + 0.1f, wr = 0.36f * vt->wheel, roofZ = (cb[2] + cb[3]) / 2;
    int sx, sz;
    int moving = (c->state != CAR_PARKED);
    glPushMatrix();
    glTranslatef(c->x, 0.0f, c->z);
    glRotatef(c->h, 0, 1, 0);

    /* bodywork, scaled to the vehicle type */
    glPushMatrix();
    glScalef(vt->sw, vt->sh, vt->sl);
    setSpec(0.55f);
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 70.0f);
    col(c->r, c->g, c->b);
    box(0, 0.52f, 0, 1.84f, 0.5f, 4.1f);
    box(0, 0.82f, (hoodF + 1.9f) / 2, 1.72f, 0.12f, 1.9f - hoodF);
    box(0, 0.82f, (-1.95f + deckE) / 2, 1.72f, 0.12f, deckE + 1.95f);
    col(0.06f, 0.10f, 0.16f);
    quadN(B3, B2, T2, T3, 0, 1.1f, -0.3f);
    quadN(B0, B1, T1, T0, 0, 1.1f, -0.3f);
    quadN(B0, B3, T3, T0, 0, 1.1f, -0.3f);
    quadN(B1, B2, T2, T1, 0, 1.1f, -0.3f);
    col(c->r * 0.9f, c->g * 0.9f, c->b * 0.9f);
    quadN(T0, T1, T2, T3, 0, 1.1f, -0.3f);
    if (c->vt == VT_SUV || c->vt == VT_VAN) {            /* roof rails */
        col(0.08f, 0.08f, 0.09f);
        box(-cb[5] * 0.85f, cb[4] + 0.04f, roofZ, 0.05f, 0.05f, cb[3] - cb[2]);
        box(cb[5] * 0.85f, cb[4] + 0.04f, roofZ, 0.05f, 0.05f, cb[3] - cb[2]);
    }
    if (c->vt == VT_ACCV) {                              /* blue accessibility roof badge */
        col(0.10f, 0.30f, 0.95f);
        box(0, cb[4] + 0.02f, roofZ, 0.55f, 0.03f, 0.50f);
        col(1, 1, 1);
        box(0, cb[4] + 0.04f, roofZ, 0.20f, 0.01f, 0.20f);
    }
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 20.0f);
    setSpec(0.0f);
    col(0.05f, 0.05f, 0.06f);
    box(0, 0.38f, 2.05f, 1.84f, 0.24f, 0.14f);
    box(0, 0.38f, -2.05f, 1.84f, 0.24f, 0.14f);
    col(c->r, c->g, c->b);
    box(-1.0f, 1.0f, cb[1] - 0.3f, 0.12f, 0.1f, 0.2f);   /* wing mirrors */
    box(1.0f, 1.0f, cb[1] - 0.3f, 0.12f, 0.1f, 0.2f);
    glDisable(GL_LIGHTING);
    col(1.0f, 0.95f, 0.75f);
    box(-0.6f, 0.66f, 2.08f, 0.4f, 0.16f, 0.05f);
    box(0.6f, 0.66f, 2.08f, 0.4f, 0.16f, 0.05f);
    if (c->braking) col(1.0f, 0.12f, 0.08f); else if (moving) col(0.75f, 0.06f, 0.05f); else col(0.35f, 0.03f, 0.03f);
    box(-0.6f, 0.66f, -2.08f, 0.4f, 0.16f, 0.05f);
    box(0.6f, 0.66f, -2.08f, 0.4f, 0.16f, 0.05f);
    if (c->vt == VT_EV) {                                /* cyan light signature + charge port */
        col(0.20f, 0.95f, 1.0f);
        box(0, 0.66f, 2.09f, 0.8f, 0.05f, 0.04f);
        box(-0.94f, 0.60f, 0, 0.03f, 0.05f, 3.6f);
        box(0.94f, 0.60f, 0, 0.03f, 0.05f, 3.6f);
        col(0.20f, 1.0f, 0.40f);
        box(0.93f, 0.80f, -1.45f, 0.05f, 0.12f, 0.12f);
    }
    glEnable(GL_LIGHTING);
    glPopMatrix();

    /* wheels (not scaled with the body) */
    for (sx = -1; sx <= 1; sx += 2)
        for (sz = -1; sz <= 1; sz += 2) {
            glPushMatrix();
            glTranslatef(sx * 0.92f * vt->sw, wr, sz * 1.3f * vt->sl);
            if (sz > 0) glRotatef(c->steer, 0, 1, 0);
            glRotatef(90, 0, 1, 0);
            glTranslatef(0, 0, -0.12f);
            col(0.04f, 0.04f, 0.045f);
            gluCylinder(quad, wr, wr, 0.24, 14, 1);
            gluDisk(quad, 0, wr, 14, 1);
            glTranslatef(0, 0, 0.24f);
            gluDisk(quad, 0, wr, 14, 1);
            col(0.62f, 0.62f, 0.68f);
            glTranslatef(0, 0, 0.004f);
            gluDisk(quad, 0, wr * 0.56f, 12, 1);
            glTranslatef(0, 0, -0.248f);
            gluDisk(quad, 0, wr * 0.56f, 12, 1);
            glPopMatrix();
        }
    glPopMatrix();
}

static void drawShadows(void) {
    int i;
    glDisable(GL_LIGHTING);
    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glDepthMask(GL_FALSE);
    for (i = 0; i < MAXCARS; i++) {
        float hw, hl;
        if (!cars[i].active || i == hideCar) continue;
        hw = 1.05f * VT[cars[i].vt].sw; hl = 2.2f * VT[cars[i].vt].sl;
        glPushMatrix();
        glTranslatef(cars[i].x, 0.07f, cars[i].z);
        glRotatef(cars[i].h, 0, 1, 0);
        glColor4f(0, 0, 0, 0.5f);
        glBegin(GL_QUADS);
        glVertex3f(-hw, 0, -hl); glVertex3f(-hw, 0, hl); glVertex3f(hw, 0, hl); glVertex3f(hw, 0, -hl);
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
        tgt = allocateSlot(nextVT, NULL);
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
    float yaw = RAD(bbYaw), rx = cosf(yaw), rz = -sinf(yaw);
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
        float sl_;
        if (!c->active) continue;
        sl_ = VT[c->vt].sl;
        lit = (c->state != CAR_PARKED) && !(c->state == CAR_LEAVING && c->cur == 0);
        fx = sinf(RAD(c->h)); fz = cosf(RAD(c->h));
        lx = cosf(RAD(c->h)); lz = -sinf(RAD(c->h));
        if (c->state != CAR_PARKED && i != hideCar) {
            float k = c->braking ? 0.75f : 0.30f;
            glowSprite(c->x - fx * 2.15f * sl_ + lx * 0.6f, 0.66f, c->z - fz * 2.15f * sl_ + lz * 0.6f, 0.9f, 1.0f, 0.1f, 0.05f, k);
            glowSprite(c->x - fx * 2.15f * sl_ - lx * 0.6f, 0.66f, c->z - fz * 2.15f * sl_ - lz * 0.6f, 0.9f, 1.0f, 0.1f, 0.05f, k);
            if (c->reversing) glowSprite(c->x - fx * 2.2f, 0.7f, c->z - fz * 2.2f, 1.0f, 1.0f, 1.0f, 1.0f, 0.55f);
        }
        if (lit) {
            if (i != hideCar) glowSprite(c->x + fx * 2.15f * sl_ + lx * 0.6f, 0.66f, c->z + fz * 2.15f * sl_ + lz * 0.6f, 1.1f, 1.0f, 0.95f, 0.7f, 0.55f);
            if (i != hideCar) glowSprite(c->x + fx * 2.15f * sl_ - lx * 0.6f, 0.66f, c->z + fz * 2.15f * sl_ - lz * 0.6f, 1.1f, 1.0f, 0.95f, 0.7f, 0.55f);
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

/* ========================== DRIVER'S SEAT OVERLAY ========================= */
static void P2(float x, float y) { glVertex2f(x, winH - y); }              /* y is measured from the top */
static void quadTop(float x0, float y0, float x1, float y1) {
    glBegin(GL_QUADS); P2(x0, y0); P2(x1, y0); P2(x1, y1); P2(x0, y1); glEnd();
}
static void hudBar(float x1, float y1, float x2, float y2, float w) {
    float dx = x2 - x1, dy = y2 - y1, L = sqrtf(dx * dx + dy * dy), nx, ny;
    if (L < 1e-3f) return;
    nx = -dy / L * w * 0.5f; ny = dx / L * w * 0.5f;
    glBegin(GL_QUADS); P2(x1 + nx, y1 + ny); P2(x2 + nx, y2 + ny); P2(x2 - nx, y2 - ny); P2(x1 - nx, y1 - ny); glEnd();
}
static void discFan(float cx, float cy, float r) {
    int k;
    glBegin(GL_TRIANGLE_FAN);
    P2(cx, cy);
    for (k = 0; k <= 28; k++) P2(cx + cosf(k * 2 * PI / 28) * r, cy - sinf(k * 2 * PI / 28) * r);
    glEnd();
}
/* dir: +1 turn left, -1 turn right, 0 straight on */
static void turnArrow(float cx, float cy, float s, int dir) {
    float w = s * 0.24f;
    if (dir == 0) {
        hudBar(cx, cy + s, cx, cy - s * 0.2f, w);
        glBegin(GL_TRIANGLES); P2(cx - s * 0.6f, cy - s * 0.2f); P2(cx + s * 0.6f, cy - s * 0.2f); P2(cx, cy - s * 1.15f); glEnd();
    } else {
        float sg = (float)(-dir), sxx = cx - sg * s * 0.4f, ty = cy - s * 0.3f, ex = sxx + sg * s * 0.85f;
        hudBar(sxx, cy + s, sxx, ty, w);
        hudBar(sxx - sg * w * 0.5f, ty, ex, ty, w);
        glBegin(GL_TRIANGLES); P2(ex + sg * s * 0.55f, ty); P2(ex, ty - s * 0.55f); P2(ex, ty + s * 0.55f); glEnd();
    }
}
static void steeringWheel(float cx, float cy, float R, float angDeg) {
    int k, N = 56;
    float r = R * 0.84f, a, ca, sa;
    glColor4f(0.055f, 0.055f, 0.065f, 1.0f);
    glBegin(GL_QUAD_STRIP);
    for (k = 0; k <= N; k++) {
        a = k * 2.0f * PI / N;
        P2(cx + cosf(a) * R, cy - sinf(a) * R);
        P2(cx + cosf(a) * r, cy - sinf(a) * r);
    }
    glEnd();
    glColor4f(0.34f, 0.36f, 0.42f, 1.0f);
    glLineWidth(2.0f);
    glBegin(GL_LINE_LOOP);
    for (k = 0; k < N; k++) P2(cx + cosf(k * 2.0f * PI / N) * R, cy - sinf(k * 2.0f * PI / N) * R);
    glEnd();
    glColor4f(0.08f, 0.08f, 0.095f, 1.0f);
    for (k = 0; k < 3; k++) {
        static const float off[3] = {0.0f, 180.0f, 270.0f};
        a = RAD(angDeg + off[k]);
        hudBar(cx, cy, cx + cosf(a) * (r + 2), cy - sinf(a) * (r + 2), R * 0.15f);
    }
    glColor4f(0.10f, 0.10f, 0.12f, 1.0f); discFan(cx, cy, R * 0.28f);
    glColor4f(0.55f, 0.60f, 0.70f, 1.0f); discFan(cx, cy, R * 0.11f);
    a = RAD(angDeg + 90.0f); ca = cosf(a); sa = sinf(a);              /* 12 o'clock marker */
    glColor4f(1.0f, 0.78f, 0.1f, 1.0f);
    hudBar(cx + ca * r * 0.92f, cy - sa * r * 0.92f, cx + ca * R, cy - sa * R, R * 0.045f);
}
static void mirrorRect(float *x, float *ytop, float *w, float *h) {
    *w = clampf(winW * 0.28f, 240.0f, 420.0f);
    *h = *w * 0.26f;
    *x = (winW - *w) * 0.5f;
    *ytop = 12.0f;
}
static float cockpitNavBottom(void) {
    float mx, mt, mw, mh;
    mirrorRect(&mx, &mt, &mw, &mh);
    return mt + mh + 14.0f + 84.0f;
}

/* ============================================================================
 *  drawCockpit
 *  First-Person Driver's Seat Interior & Cockpit Renderer:
 *  Draws the complete inside-the-car perspective:
 *    - Vehicle hood painted in vehicle's active body color
 *    - Molded dashboard and front A-pillar windscreen framing
 *    - Rear-view mirror frame housing the real-time rear render pass
 *    - Working instrument cluster (digital speed, gear, speedometer needle)
 *    - Realistic steering wheel rotating synchronously with user steering input
 *    - Head-Up in-windscreen navigation display with dynamic turn arrows
 *    - Parking radar alignment feedback and voice guidance caption banner
 * ============================================================================ */
static void drawCockpit(void) {
    const Car *c = &cars[playerIdx];
    static const float HOOD[VT_COUNT] = {0.735f, 0.715f, 0.705f, 0.74f, 0.72f, 0.775f};
    float W = winW, H = winH, cx = W * 0.5f, mx, mt, mw, mh, hood = HOOD[c->vt], w, ny, nw = 390.0f, ctop = 0.822f * H;
    char buf[160], nm[8];
    int kmh = (int)(fabsf(c->v) * 8.0f);

    /* bonnet in the car's own colour */
    glColor4f(c->r * 0.55f + 0.04f, c->g * 0.55f + 0.04f, c->b * 0.55f + 0.04f, 1.0f);
    glBegin(GL_QUADS); P2(0.15f * W, 0.86f * H); P2(0.85f * W, 0.86f * H); P2(0.665f * W, hood * H); P2(0.335f * W, hood * H); glEnd();
    glColor4f(fminf(1.0f, c->r * 0.75f + 0.08f), fminf(1.0f, c->g * 0.75f + 0.08f), fminf(1.0f, c->b * 0.75f + 0.08f), 0.55f);
    glBegin(GL_QUADS); P2(0.40f * W, 0.86f * H); P2(0.60f * W, 0.86f * H); P2(0.555f * W, hood * H); P2(0.445f * W, hood * H); glEnd();
    /* dashboard */
    glColor4f(0.045f, 0.05f, 0.065f, 1.0f);
    glBegin(GL_POLYGON);
    P2(0, H); P2(0, 0.87f * H); P2(0.22f * W, 0.805f * H); P2(0.5f * W, 0.785f * H); P2(0.78f * W, 0.805f * H); P2(W, 0.87f * H); P2(W, H);
    glEnd();
    glColor4f(0.30f, 0.33f, 0.40f, 1.0f);
    glLineWidth(2.0f);
    glBegin(GL_LINE_STRIP);
    P2(0, 0.87f * H); P2(0.22f * W, 0.805f * H); P2(0.5f * W, 0.785f * H); P2(0.78f * W, 0.805f * H); P2(W, 0.87f * H);
    glEnd();
    /* A-pillars and roof header */
    glColor4f(0.035f, 0.04f, 0.05f, 1.0f);
    glBegin(GL_QUADS); P2(0, 0); P2(0.075f * W, 0); P2(0.022f * W, 0.83f * H); P2(0, 0.86f * H); glEnd();
    glBegin(GL_QUADS); P2(W, 0); P2(W - 0.075f * W, 0); P2(W - 0.022f * W, 0.83f * H); P2(W, 0.86f * H); glEnd();
    glBegin(GL_QUADS); P2(0, 0); P2(W, 0); P2(W, 0.035f * H); P2(0, 0.05f * H); glEnd();
    /* rear-view mirror frame (the mirror image itself was rendered into this rectangle) */
    mirrorRect(&mx, &mt, &mw, &mh);
    glColor4f(0.03f, 0.03f, 0.04f, 1.0f);
    hudBar(cx, 0, cx, mt, 10.0f);
    quadTop(mx - 8, mt - 8, mx + mw + 8, mt);
    quadTop(mx - 8, mt + mh, mx + mw + 8, mt + mh + 8);
    quadTop(mx - 8, mt - 8, mx, mt + mh + 8);
    quadTop(mx + mw, mt - 8, mx + mw + 8, mt + mh + 8);
    glColor4f(1, 1, 1, 0.06f);
    quadTop(mx, mt, mx + mw * 0.35f, mt + mh);

    /* instrument cluster (seen through the wheel) */
    w = fmaxf(0.30f * W, 330.0f);
    hudPanel(cx - w / 2, ctop, w, 0.105f * H);
    sprintf(buf, "%d", kmh);
    glColor3f(0.3f, 1.0f, 0.9f);
    hudText(cx - glutBitmapLength(GLUT_BITMAP_TIMES_ROMAN_24, (const unsigned char *)buf) / 2.0f, ctop + 0.048f * H, GLUT_BITMAP_TIMES_ROMAN_24, buf);
    glColor3f(0.75f, 0.85f, 1.0f);
    hudText(cx - 16, ctop + 0.070f * H, GLUT_BITMAP_HELVETICA_12, "km/h");
    glColor3f(1, 1, 1);
    sprintf(buf, "GEAR %s", c->v < -0.15f ? "R" : (c->v > 0.15f ? "D" : "N"));
    hudText(cx - w / 2 + 16, ctop + 0.040f * H, GLUT_BITMAP_HELVETICA_12, buf);
    if (playerTarget >= 0) {
        slotName(playerTarget, nm);
        sprintf(buf, "SLOT %s", nm);
        glColor3f(0.3f, 1.0f, 0.4f);
        hudText(cx + w / 2 - 16 - glutBitmapLength(GLUT_BITMAP_HELVETICA_12, (const unsigned char *)buf), ctop + 0.040f * H, GLUT_BITMAP_HELVETICA_12, buf);
    }
    glColor3f(0.2f, 0.24f, 0.32f);
    quadTop(cx - w / 2 + 16, ctop + 0.083f * H, cx + w / 2 - 16, ctop + 0.092f * H);
    glColor3f(0.3f, 1.0f, 0.5f);
    quadTop(cx - w / 2 + 16, ctop + 0.083f * H, cx - w / 2 + 16 + (w - 32) * fminf(1.0f, fabsf(c->v) / VT[c->vt].vmax), ctop + 0.092f * H);

    /* steering wheel - turns with the front wheels */
    steeringWheel(cx, 0.99f * H, 0.205f * H, c->steer * 4.0f);

    /* windscreen navigation display */
    ny = mt + mh + 14.0f;
    hudPanel(cx - nw / 2, ny, nw, 84);
    if (playerTarget >= 0) {
        glColor3f(0.3f, 1.0f, 0.5f);
        if (navFinal) hudText(cx - nw / 2 + 32, ny + 56, GLUT_BITMAP_TIMES_ROMAN_24, "P");
        else turnArrow(cx - nw / 2 + 48, ny + 46, 24.0f, navDir);
        glColor3f(1, 1, 1);
        hudText(cx - nw / 2 + 96, ny + 30, GLUT_BITMAP_HELVETICA_18, navText);
        sprintf(buf, "%d m", (int)(navDist + 0.5f));
        glColor3f(0.3f, 1.0f, 0.9f);
        hudText(cx - nw / 2 + 96, ny + 58, GLUT_BITMAP_TIMES_ROMAN_24, buf);
        glColor3f(0.8f, 0.88f, 1.0f);
        hudText(cx - nw / 2 + 96, ny + 76, GLUT_BITMAP_HELVETICA_12, navSub);
    } else {
        glColor3f(1.0f, 0.8f, 0.3f);
        hudText(cx - nw / 2 + 24, ny + 48, GLUT_BITMAP_HELVETICA_18, "No slot allotted - press T");
    }

    /* parking hint + progress bar just above the dashboard */
    if (hint[0]) {
        float hy = 0.70f * H, hw = (float)glutBitmapLength(GLUT_BITMAP_HELVETICA_18, (const unsigned char *)hint);
        hudPanel(cx - hw / 2 - 16, hy, hw + 32, 34);
        if (playerAligned) glColor3f(0.3f, 1.0f, 0.4f); else glColor3f(1.0f, 0.85f, 0.2f);
        hudText(cx - hw / 2, hy + 23, GLUT_BITMAP_HELVETICA_18, hint);
        if (c->parkTimer > 0) {
            glColor3f(0.3f, 1.0f, 0.4f);
            quadTop(cx - hw / 2 - 16, hy + 38, cx - hw / 2 - 16 + (hw + 32) * fminf(1.0f, c->parkTimer / 0.9f), hy + 46);
        }
    }

    /* voice caption */
    if (voiceOn && voiceShownT > 0.0f) {
        void *f = GLUT_BITMAP_HELVETICA_18;
        float vw = (float)glutBitmapLength(f, (const unsigned char *)voiceShown), vy = 0.625f * H;
        if (vw > W - 90) { f = GLUT_BITMAP_HELVETICA_12; vw = (float)glutBitmapLength(f, (const unsigned char *)voiceShown); }
        hudPanel(cx - vw / 2 - 14, vy, vw + 28, 32);
        glColor3f(0.7f, 0.92f, 1.0f);
        hudText(cx - vw / 2, vy + 22, f, voiceShown);
    }

    /* compact info card, top-left */
    hudPanel(16, 16, 310, 104);
    glColor3f(1, 1, 1);
    hudText(30, 42, GLUT_BITMAP_HELVETICA_18, VT[c->vt].name);
    glColor3f(0.3f, 1.0f, 0.5f);
    if (playerTarget >= 0) {
        slotName(playerTarget, nm);
        sprintf(buf, "Allotted slot %s  (%s)", nm, typeName(slotTypeOf(playerTarget)));
    } else sprintf(buf, "No slot allotted");
    hudText(30, 64, GLUT_BITMAP_HELVETICA_12, buf);
    glColor3f(0.85f, 0.9f, 1.0f);
    hudText(30, 84, GLUT_BITMAP_HELVETICA_12, "C: change view  |  drag mouse: look around");
    sprintf(buf, "G: voice %s%s  |  T: other slot  |  X: cancel", voiceOn ? "ON" : "OFF", (voiceOn && !voiceOk) ? " (captions)" : "");
    hudText(30, 102, GLUT_BITMAP_HELVETICA_12, buf);
}

static void drawHUD(void) {
    int s, i, nFree = 0, nRes = 0, nOcc = 0, nLeav = 0, evFree = 0, evTot = 0, accFree = 0, accTot = 0, moving = 0, cockpit = (playerIdx >= 0 && camMode == 3);
    char buf[160], nm[8];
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

    if (cockpit) drawCockpit();
    else {
    hudPanel(16, 16, 330, 396);
    glColor3f(1, 1, 1);
    hudText(32, 46, GLUT_BITMAP_TIMES_ROMAN_24, "NaviPark");
    glColor3f(0.75f, 0.85f, 1.0f);
    hudText(32, 66, GLUT_BITMAP_HELVETICA_12, "3D Smart Parking System v3 (C / OpenGL)");
    y = 96;
    sprintf(buf, "%d", NSLOT); hudRow(32, y, "Total Slots", buf); y += 24;
    sprintf(buf, "%d", nFree); hudRow(32, y, "Available", buf); y += 24;
    sprintf(buf, "%d", nOcc); hudRow(32, y, "Occupied", buf); y += 24;
    sprintf(buf, "%d  (%d moving)", nRes + nLeav, moving); hudRow(32, y, "Reserved / Busy", buf); y += 24;
    sprintf(buf, "%d / %d free", evFree, evTot); hudRow(32, y, "EV Slots", buf); y += 24;
    sprintf(buf, "%d / %d free", accFree, accTot); hudRow(32, y, "Accessible", buf); y += 24;
    sprintf(buf, "%d %%", (nOcc * 100) / NSLOT); hudRow(32, y, "Occupancy", buf); y += 24;
    hudRow(32, y, "Next vehicle", VT[nextVT].name); y += 24;
    hudRow(32, y, "Colour", nextColor < 0 ? "Random" : COLOR_NAMES[nextColor]);
    if (nextColor >= 0) hudSwatch(32 + 190 + 80, y - 14, CAR_COLORS[nextColor][0], CAR_COLORS[nextColor][1], CAR_COLORS[nextColor][2]);
    y += 24;
    sprintf(buf, "%s%s", voiceOn ? "ON" : "OFF", (voiceOn && !voiceOk) ? " (captions)" : "");
    hudRow(32, y, "Voice guide (G)", buf); y += 30;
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

    {
        void *F = GLUT_BITMAP_HELVETICA_12;
        float py = winH - 16 - 318;
        hudPanel(16, py, 430, 318);
        y = py + 26;
        glColor3f(1, 1, 1); hudText(30, y, GLUT_BITMAP_HELVETICA_18, "Controls"); y += 22;
        glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, F, "NO CAR:"); y += 16;
        glColor3f(0.85f, 0.9f, 1.0f);
        hudText(30, y, F, "LEFT/RIGHT select slot | PGUP/PGDN row | DOWN remove car"); y += 15;
        hudText(30, y, F, "UP create car + driver view | A auto-valet"); y += 20;
        glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, F, "CREATE CARS:"); y += 16;
        glColor3f(0.85f, 0.9f, 1.0f);
        hudText(30, y, F, "V next type | K colour | 1-6 pick type directly"); y += 15;
        hudText(30, y, F, "1 Hatch  2 Sedan  3 SUV  4 Electric  5 Accessible  6 Van"); y += 20;
        glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, F, "DRIVING:"); y += 16;
        glColor3f(0.85f, 0.9f, 1.0f);
        hudText(30, y, F, "UP gas | DOWN brake/reverse | LEFT/RIGHT steer"); y += 15;
        hudText(30, y, F, "SPACE handbrake | H horn | T other slot | X cancel car"); y += 20;
        glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, F, "VIEW:"); y += 16;
        glColor3f(0.85f, 0.9f, 1.0f);
        hudText(30, y, F, "C camera: overview / follow / chase / DRIVER SEAT"); y += 15;
        hudText(30, y, F, "mouse drag: orbit or look around | wheel zoom | R reset"); y += 20;
        glColor3f(1.0f, 0.9f, 0.4f); hudText(30, y, F, "ALWAYS:"); y += 16;
        glColor3f(0.85f, 0.9f, 1.0f);
        hudText(30, y, F, "G voice | E emergency | M sound | P screenshot | ESC exit");
        y += 18;
        sprintf(buf, "Sound: %s", audioMuted() ? "OFF" : "ON");
        glColor3f(0.6f, 1.0f, 0.7f);
        hudText(30, y, F, buf);
    }

    if (playerIdx >= 0) {
        const Car *c = &cars[playerIdx];
        float px = winW - 16 - 300, py = winH - 16 - 150;
        hudPanel(px, py, 300, 150);
        glColor3f(1, 1, 1);
        sprintf(buf, "YOUR CAR - %s", VT[c->vt].name);
        hudText(px + 16, py + 28, GLUT_BITMAP_HELVETICA_18, buf);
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
        glVertex2f(px + 16, winH - py - 78); glVertex2f(px + 16 + 268 * fminf(1.0f, fabsf(c->v) / VT[c->vt].vmax), winH - py - 78);
        glVertex2f(px + 16 + 268 * fminf(1.0f, fabsf(c->v) / VT[c->vt].vmax), winH - py - 88); glVertex2f(px + 16, winH - py - 88);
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

    if (!cockpit && voiceOn && voiceShownT > 0.0f) {          /* voice caption (orbit views) */
        void *f = GLUT_BITMAP_HELVETICA_18;
        float vw = (float)glutBitmapLength(f, (const unsigned char *)voiceShown);
        if (vw > winW - 900) { f = GLUT_BITMAP_HELVETICA_12; vw = (float)glutBitmapLength(f, (const unsigned char *)voiceShown); }
        hudPanel((winW - vw) / 2 - 14, winH - 16 - 92, vw + 28, 32);
        glColor3f(0.7f, 0.92f, 1.0f);
        hudText((winW - vw) / 2, winH - 16 - 70, f, voiceShown);
    }
    }
    if (msgTimer > 0.0f) {
        float w = (float)glutBitmapLength(GLUT_BITMAP_HELVETICA_18, (const unsigned char *)msg);
        float mx = (winW - w) / 2;
        float my = cockpit ? cockpitNavBottom() + 10.0f : winH - 16 - 40;
        if (mx < 440 && !cockpit) mx = 440;
        hudPanel(mx - 16, my, w + 32, 40);
        glColor3f(1.0f, 0.95f, 0.6f);
        hudText(mx, my + 26, GLUT_BITMAP_HELVETICA_18, msg);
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
static void placeLights(void) {
    int k;
    GLfloat moon[] = {-0.3f, 1.0f, 0.5f, 0.0f};
    glLightfv(GL_LIGHT0, GL_POSITION, moon);
    for (k = 0; k < 7; k++) {
        GLfloat pos[4];
        pos[0] = LAMP[LIT[k]][2]; pos[1] = 5.4f; pos[2] = LAMP[LIT[k]][3]; pos[3] = 1.0f;
        glLightfv(GL_LIGHT1 + k, GL_POSITION, pos);
    }
}

static void renderScene(void) {
    int i;
    drawEnvironment();
    drawSlotPaint();
    drawSlotStatus();
    drawShadows();
    for (i = 0; i < MAXCARS; i++) if (cars[i].active && i != hideCar) drawCar(&cars[i]);
    drawGuidance();
    drawSelector();
    drawEffects();
}

static void setProjection(float fov, float aspect, float zn) {
    glMatrixMode(GL_PROJECTION);
    glLoadIdentity();
    gluPerspective(fov, aspect, zn, 300.0);
    glMatrixMode(GL_MODELVIEW);
}

/* Eye position and look direction for the driver (rear = 0) or the rear-view mirror (rear = 1).
   Seat is on the right (right-hand drive); the head can be turned with the mouse. */
static void cockpitPose(const Car *c, int rear, float *eye, float *dir, float *yawOut) {
    const VType *vt = &VT[c->vt];
    float s = sinf(RAD(c->h)), co = cosf(RAD(c->h));
    float lx = rear ? 0.0f : -0.38f * vt->sw, lz = rear ? -0.9f * vt->sl : 0.18f * vt->sl;
    float yaw, pit;
    eye[0] = c->x + lx * co + lz * s;
    eye[1] = rear ? 0.55f + 0.55f * vt->sh : 0.45f + 0.62f * vt->sh;
    eye[2] = c->z - lx * s + lz * co;
    if (rear) { yaw = c->h + 180.0f; pit = -1.5f; }
    else { yaw = c->h + headYaw + c->steer * 0.12f; pit = headPitch - 2.0f; }
    dir[0] = sinf(RAD(yaw)) * cosf(RAD(pit));
    dir[1] = sinf(RAD(pit));
    dir[2] = cosf(RAD(yaw)) * cosf(RAD(pit));
    *yawOut = yaw;
}

/* ============================================================================
 *  drawMirrorView
 *  Rear-View Mirror Secondary Render Pass:
 *  Configures a clipped viewport and projection matrix simulating looking
 *  backwards out the rear window. Renders the 3D parking scene with horizontal
 *  reflection and paints it into the on-screen rear-view mirror frame.
 * ============================================================================ */
static void drawMirrorView(void) {
    float mx, mt, mw, mh, eye[3], dir[3], yaw, gy;
    mirrorRect(&mx, &mt, &mw, &mh);
    gy = winH - mt - mh;
    cockpitPose(&cars[playerIdx], 1, eye, dir, &yaw);
    glEnable(GL_SCISSOR_TEST);
    glViewport((int)mx, (int)gy, (int)mw, (int)mh);
    glScissor((int)mx, (int)gy, (int)mw, (int)mh);
    glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
    glMatrixMode(GL_PROJECTION);
    glLoadIdentity();
    glScalef(-1.0f, 1.0f, 1.0f);                      /* mirror image */
    gluPerspective(40.0, mw / mh, 0.3, 300.0);
    glMatrixMode(GL_MODELVIEW);
    glLoadIdentity();
    gluLookAt(eye[0], eye[1], eye[2], eye[0] + dir[0], eye[1] + dir[1], eye[2] + dir[2], 0, 1, 0);
    bbYaw = yaw + 180.0f;
    placeLights();
    renderScene();
    glDisable(GL_SCISSOR_TEST);
    glViewport(0, 0, (int)winW, (int)winH);
}

/* ============================================================================
 *  display
 *  Primary OpenGL Render Pipeline Callback:
 *  Coordinates view frustum setup (first-person driver perspective or orbital
 *  manager overview), lighting orientation, 3D environment rendering, vehicle
 *  meshes, shadow projections, navigation paths, secondary rear-view mirror pass,
 *  and 2D HUD / cockpit dashboard overlays.
 * ============================================================================ */
static void display(void) {
    int cockpit = (playerIdx >= 0 && camMode == 3);
    float aspect = winW / winH;
    glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
    hideCar = cockpit ? playerIdx : -1;
    glMatrixMode(GL_MODELVIEW);
    glLoadIdentity();
    if (cockpit) {
        float eye[3], dir[3], yaw;
        cockpitPose(&cars[playerIdx], 0, eye, dir, &yaw);
        setProjection(72.0f, aspect, 0.25f);
        gluLookAt(eye[0], eye[1], eye[2], eye[0] + dir[0], eye[1] + dir[1], eye[2] + dir[2], 0, 1, 0);
        bbYaw = yaw + 180.0f;
    } else {
        float yaw = RAD(camYaw), pit = RAD(camPitch);
        setProjection(45.0f, aspect, 1.0f);
        gluLookAt(camTX + camRCur * cosf(pit) * sinf(yaw), camRCur * sinf(pit), camTZ + camRCur * cosf(pit) * cosf(yaw),
                  camTX, 0, camTZ, 0, 1, 0);
        bbYaw = camYaw;
    }
    placeLights();
    renderScene();
    if (cockpit) drawMirrorView();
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
    else if (key == 'r' || key == 'R') { camYaw = -12; camPitch = 48; camRMode[0] = 56; camRMode[1] = 26; camRMode[2] = 18; headYaw = headPitch = 0; }
    else if (key == 'e' || key == 'E') toggleEmergency();
    else if (key == 'p' || key == 'P') saveScreenshot();
    else if (key == 'm' || key == 'M') { audioToggleMute(); setMsg("Sound %s", audioMuted() ? "OFF" : "ON"); }
    else if (key == 'a' || key == 'A') valetPark();
    else if (key == 'h' || key == 'H') { sfx(SFX_HORN); if (playerIdx >= 0) addRing(cars[playerIdx].x, cars[playerIdx].z, 1.0f, 1.0f, 0.6f); }
    else if (key == 'c' || key == 'C') {
        static const char *CN[4] = {"Overview", "Follow", "Chase", "Driver's seat"};
        if (playerIdx >= 0) { camMode = (camMode + 1) % 4; headYaw = headPitch = 0; sfx(SFX_BLIP); setMsg("Camera: %s", CN[camMode]); }
    }
    else if (key == 'v' || key == 'V') {
        nextVT = (nextVT + 1) % VT_COUNT; sfx(SFX_BLIP);
        setMsg("Next car: %s  (allotted a %s bay)", VT[nextVT].name, typeName(VT[nextVT].zone));
    }
    else if (key >= '1' && key <= '6') {
        nextVT = key - '1'; sfx(SFX_BLIP);
        setMsg("Next car: %s  (allotted a %s bay)", VT[nextVT].name, typeName(VT[nextVT].zone));
    }
    else if (key == 'k' || key == 'K') {
        nextColor = (nextColor + 2) % 9 - 1; sfx(SFX_BLIP);
        setMsg("Next car colour: %s", nextColor < 0 ? "Random" : COLOR_NAMES[nextColor]);
    }
    else if (key == 'g' || key == 'G') {
        if (voiceOn) { voiceOut("", 1); voiceOn = 0; voicePending[0] = 0; voiceShownT = 0; setMsg("Voice guidance OFF"); }
        else { voiceOn = 1; setMsg("Voice guidance ON%s", voiceOk ? "" : " (no speech engine found - captions only)"); voiceSay("Voice guidance on.", 1); }
    }
    else if (key == 'x' || key == 'X') { if (playerIdx >= 0) removePlayerCar("Your car was removed."); }
    else if (key == 't' || key == 'T') {
        if (playerIdx >= 0 && cars[playerIdx].state == CAR_DRIVING) {
            int k, old = playerTarget;
            for (k = 1; k < NSLOT; k++) {
                int s = (old + k + NSLOT) % NSLOT;
                if (slotState[s] == SLOT_FREE && slotAllowed(cars[playerIdx].vt, s)) {
                    char sp[12], line[160];
                    reserveFor(s, playerIdx);
                    if (old >= 0 && slotState[old] == SLOT_RESERVED && slotCar[old] == playerIdx) { slotState[old] = SLOT_FREE; slotCar[old] = -1; }
                    playerTarget = s;
                    playerRoute = routeIndexFor(&cars[playerIdx], s);
                    resetNav();
                    navIdx = playerRoute;
                    slotSay(s, sp);
                    sprintf(line, "New slot allotted. Slot %s, in %s.", sp, zoneSay(slotTypeOf(s)));
                    voiceSay(line, 1);
                    slotName(s, sp);
                    setMsg("New slot allotted: %s (%s)", sp, typeName(slotTypeOf(s)));
                    break;
                }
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
    if (playerIdx >= 0 && camMode == 3) {                      /* turn your head in the driver's seat */
        headYaw = clampf(headYaw - (x - lastMX) * 0.3f, -130.0f, 130.0f);
        headPitch = clampf(headPitch - (y - lastMY) * 0.2f, -30.0f, 35.0f);
    } else {
        camYaw -= (x - lastMX) * 0.4f;
        camPitch += (y - lastMY) * 0.4f;
        camPitch = clampf(camPitch, 8.0f, 89.0f);
    }
    lastMX = x; lastMY = y;
}

static void wheel(int wheelNo, int dir, int x, int y) {
    (void)wheelNo; (void)x; (void)y;
    if (camMode < 3) camRMode[camMode] = clampf(camRMode[camMode] - dir * 2.5f, 10.0f, 130.0f);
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
    glutCreateWindow("NaviPark v3 - 3D Smart Parking System (OpenGL)");
    initApp();
    audioInit();
    voiceInit();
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