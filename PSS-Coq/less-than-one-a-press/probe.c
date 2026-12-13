/* Input and observation plugin for the original Japanese release. */
#define M64P_PLUGIN_PROTOTYPES
#include <mupen64plus/m64p_common.h>
#include <mupen64plus/m64p_debugger.h>
#include <mupen64plus/m64p_plugin.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MARIO = 0x80339e00, POOL = 0x8033c118, GLOBAL_TIMER = 0x8032c694,
    LEVEL = 0x8032ce98, AREA = 0x8033a75a, MARIO_OBJECT = 0x8035fde8,
    TIME_STOP = 0x8033c110, SEGMENTS = 0x8033a090,
    FREEFALL = 0x0100088c, NUM_OBJECTS = 240, OBJECT_SIZE = 0x260
};
static ptr_DebugMemRead32 read32;
static ptr_DebugMemRead16 read16;
static ptr_DebugMemWrite32 write32;
static unsigned poll, first_tick, last_tick = ~0u, box, child;
static unsigned box_behavior, child_behavior;
static int second_pound;
static FILE *trace;

static float read_float(unsigned address) {
    uint32_t word = read32(address);
    float value;
    memcpy(&value, &word, sizeof(value));
    return value;
}

static void write_float(unsigned address, float value) {
    uint32_t word;
    memcpy(&word, &value, sizeof(word));
    write32(address, word);
}

/* The only memory writes during each run. Supply all three position copies
 * and peakHeight; leave floor, ceiling, objects, save and camera untouched. */
static void seed_freefall(unsigned mario_object, float x, float y) {
    const float pos[] = {x, y, 5770.0f};
    for (unsigned i = 0; i < 3; i++) {
        write_float(MARIO + 0x3c + 4*i, pos[i]);
        write_float(mario_object + 0xa0 + 4*i, pos[i]);
        write_float(mario_object + 0x20 + 4*i, pos[i]);
    }
    write32(MARIO + 0x0c, FREEFALL);
    write32(MARIO + 0x18, 0); /* paired 16-bit action state and timer */
    write32(MARIO + 0x1c, 0); /* action argument */
    write_float(MARIO + 0x48, 0);
    write_float(MARIO + 0x4c, -16);
    write_float(MARIO + 0x50, 0);
    write_float(MARIO + 0x54, 0);
    write_float(MARIO + 0xbc, y);
}

static void locate_actors(void) {
    if (box && child) return;
    for (unsigned i = 0; i < NUM_OBJECTS; i++) {
        unsigned obj = POOL + OBJECT_SIZE*i;
        if (!read16(obj + 0x74) || read_float(obj + 0xa0) != -6385
            || read_float(obj + 0xa8) != 5770) continue;
        if (!box && read_float(obj + 0xa4) == -4200) {
            box = obj;
            box_behavior = read32(obj + 0x20c);
        } else if (box && obj != box && read32(obj + 0x68) == box
                   && ((read32(obj + 0x188) >> 16) & 0xff) == 8) {
            child = obj;
            child_behavior = read32(obj + 0x20c);
        }
    }
}

static int same_actor(unsigned address, unsigned behavior) {
    return address && read16(address + 0x74) && read32(address + 0x20c) == behavior;
}

EXPORT m64p_error CALL PluginStartup(m64p_dynlib_handle core, void *context,
                                     void (*callback)(void *, int, const char *)) {
    (void)context;
    (void)callback;
    read32 = dlsym(core, "DebugMemRead32");
    read16 = dlsym(core, "DebugMemRead16");
    write32 = dlsym(core, "DebugMemWrite32");
    trace = fopen(getenv("PSS_TRACE"), "w");
    if (!trace || !read32 || !read16 || !write32) return M64ERR_INCOMPATIBLE;
    fputs("tick,poll,buttons,action,state,timer,x,y,z,vy,floor,platform,box,box_behavior,box_action,box_timer,star,star_behavior,star_parent,star_param,star_action,star_type,star_y,time_stop,stars,used\n", trace);
    return M64ERR_SUCCESS;
}

EXPORT void CALL GetKeys(int control, BUTTONS *pad) {
    memset(pad, 0, sizeof(*pad));
    if (control) return;
    poll++;
    if (poll >= 150 && poll < 156) pad->START_BUTTON = 1;
    if (poll >= 210 && poll < 390 && poll % 4 == 0 && read16(LEVEL) != 27) {
        if (read16(LEVEL) < 27) pad->D_DPAD = 1;
        else pad->U_DPAD = 1;
    }
    if (poll >= 400 && poll < 406) pad->START_BUTTON = 1;
    unsigned mario_object = read32(MARIO_OBJECT);
    if (poll < 406 || read16(LEVEL) != 27 || read16(AREA) != 1
        || !mario_object || !read32(MARIO + 0x90)) return;
    unsigned now = read32(GLOBAL_TIMER);
    if (now == last_tick) return;
    last_tick = now;
    if (!first_tick) first_tick = now;
    unsigned tick = now - first_tick;
    locate_actors();
    if (tick == 40) {
        if (!box) abort();
        seed_freefall(mario_object, -6385 + atoi(getenv("PSS_DX")), atoi(getenv("PSS_Y")));
        pad->Z_TRIG = 1;
    }
    if (tick > 40 && !second_pound && atoi(getenv("PSS_SECOND")) && box
        && read32(box + 0x14c) == 3 && read32(MARIO + 0x0c) == FREEFALL) {
        pad->Z_TRIG = 1;
        second_pound = 1;
    }
    if (tick < 39 || tick > 190) return;
    int have_box = same_actor(box, box_behavior);
    int have_child = same_actor(child, child_behavior) && read32(child + 0x68) == box;
    unsigned segment = read32(SEGMENTS + 19*4) | 0x80000000u;
    fprintf(trace, "%u,%u,%u,%08x,%u,%u,%.8g,%.8g,%.8g,%.8g,%.8g,%08x,"
            "%08x,%04x,%d,%d,%08x,%04x,%08x,%08x,%d,%08x,%.8g,%u,%u,%08x\n",
            tick, poll, pad->Z_TRIG ? 8192u : 0u, read32(MARIO + 0x0c),
            read16(MARIO + 0x18), read16(MARIO + 0x1a), read_float(MARIO + 0x3c),
            read_float(MARIO + 0x40), read_float(MARIO + 0x44), read_float(MARIO + 0x4c),
            read_float(MARIO + 0x70), read32(mario_object + 0x214),
            box, box ? box_behavior-segment : 0, have_box ? (int)read32(box + 0x14c) : -1,
            have_box ? (int)read32(box + 0x154) : -1, child, child ? child_behavior-segment : 0,
            have_child ? read32(child + 0x68) : 0, have_child ? read32(child + 0x188) : 0,
            have_child ? (int)read32(child + 0x14c) : -1, have_child ? read32(child + 0x130) : 0,
            have_child ? read_float(child + 0xa4) : 0, read32(TIME_STOP),
            read16(MARIO + 0xaa), read32(MARIO + 0x80));
}

EXPORT m64p_error CALL PluginShutdown(void) {
    if (trace) fclose(trace);
    return M64ERR_SUCCESS;
}
EXPORT m64p_error CALL PluginGetVersion(m64p_plugin_type *t, int *v, int *av,
                                        const char **name, int *cap) {
    if (t) *t = M64PLUGIN_INPUT;
    if (v) *v = 0x100;
    if (av) *av = 0x020100;
    if (name) *name = "PSS box-star seeded finish";
    if (cap) *cap = 0;
    return M64ERR_SUCCESS;
}
EXPORT void CALL InitiateControllers(CONTROL_INFO c) {
    for (int i=0; i<4; i++) {
        c.Controls[i].Present = !i;
        c.Controls[i].RawData = 0;
        c.Controls[i].Plugin = PLUGIN_NONE;
        c.Controls[i].Type = CONT_TYPE_STANDARD;
    }
}
EXPORT int CALL RomOpen(void) { return 1; }
EXPORT void CALL RomClosed(void) {}
EXPORT void CALL ControllerCommand(int c, unsigned char *v) { (void)c; (void)v; }
EXPORT void CALL ReadController(int c, unsigned char *v) { (void)c; (void)v; }
EXPORT void CALL SDL_KeyDown(int m, int k) { (void)m; (void)k; }
EXPORT void CALL SDL_KeyUp(int m, int k) { (void)m; (void)k; }
EXPORT void CALL RenderCallback(void) {}
EXPORT void CALL SendVRUWord(uint16_t l, uint16_t *w, uint8_t n) { (void)l; (void)w; (void)n; }
EXPORT void CALL SetMicState(int s) { (void)s; }
EXPORT void CALL ReadVRUResults(uint16_t *a, uint16_t *b, uint16_t *c, uint16_t *d,
                                uint16_t *e, uint16_t *f) {
    if (a) *a=0;
    if (b) *b=0;
    if (c) *c=0;
    if (d) *d=0;
    if (e) *e=0;
    (void)f;
}
EXPORT void CALL ClearVRUWords(uint8_t n) { (void)n; }
EXPORT void CALL SetVRUWordMask(uint8_t n, uint8_t *m) { (void)n; (void)m; }
