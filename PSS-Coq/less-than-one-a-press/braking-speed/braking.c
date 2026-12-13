/* Controller replay and optional synthetic slope comparison on the JP ROM. */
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
    MARIO=0x80339e00, TIMER=0x8032c694, LEVEL=0x8032ce98,
    AREA=0x8033a75a, MARIO_OBJECT=0x8035fde8, BRAKING=0x04000445
};
static ptr_DebugMemRead32 r32;
static ptr_DebugMemRead16 r16;
static ptr_DebugMemWrite32 w32;
static ptr_DebugMemWrite16 w16;
static FILE *trace, *inputs;
static unsigned poll, tick, last_timer=~0u;
static int remaining, buttons, stick_x, stick_y;
static const char *mode;

static float read_float(unsigned a) {
    uint32_t bits=r32(a); float value;
    memcpy(&value,&bits,sizeof(value));
    return value;
}
static void write_float(unsigned a,float value) {
    uint32_t bits;
    memcpy(&bits,&value,sizeof(bits));
    w32(a,bits);
}

static void place_on_slope(void) {
    const int corners[9]={-4057,4137,3312,-3930,3523,1674,-3930,4137,1059};
    unsigned floor=r32(MARIO+0x68), face=0;
    for(int d=-1250;d<=1250;d++) {
        unsigned candidate=floor+d*48;
        int i=0;
        while(i<9 && (int16_t)r16(candidate+10+i*2)==corners[i]) i++;
        if(i==9){ face=candidate; break; }
    }
    if(!face || r32(MARIO+12)!=BRAKING) {
        fprintf(stderr,"Unexpected state at the synthetic comparison point\n");
        abort();
    }
    const int positive_z=!strcmp(mode,"positive-z");
    const int rollout=!strcmp(mode,"b-transfer");
    const float x=rollout?-3961.182470990883f:positive_z?-3934.2333333333f:-4048.5333333333f;
    const float y=rollout?3913.360147809294f:positive_z?4113.00244140625f:4107.38916015625f;
    const float z=rollout?1836.1860324812735f:positive_z?1154.6f:3182.3f;
    write_float(MARIO+0x3c,x); write_float(MARIO+0x40,y); write_float(MARIO+0x44,z);
    w32(MARIO+0x68,face); write_float(MARIO+0x70,y);
    w16(MARIO+0x2e,(uint16_t)(rollout?-552:positive_z?-576:32176)); write_float(MARIO+0x54,35.0f);
}

EXPORT m64p_error CALL PluginStartup(m64p_dynlib_handle core,void *context,
                                      void (*debug)(void *,int,const char *)) {
    (void)context; (void)debug;
    r32=dlsym(core,"DebugMemRead32"); r16=dlsym(core,"DebugMemRead16");
    w32=dlsym(core,"DebugMemWrite32"); w16=dlsym(core,"DebugMemWrite16");
    mode=getenv("PSS_BRAKING_CASE");
    inputs=fopen(getenv("PSS_BRAKING_INPUTS"),"r");
    trace=fopen(getenv("PSS_BRAKING_TRACE"),"w");
    if(!r32||!r16||!w32||!w16||!mode||!inputs||!trace)return M64ERR_INCOMPATIBLE;
    char header[80];
    if(!fgets(header,sizeof(header),inputs))return M64ERR_INPUT_INVALID;
    fprintf(trace,"tick,action,speed,x,y,z,floor_y,face_yaw,floor_v1_x,floor_v1_y,floor_v1_z\n");
    return M64ERR_SUCCESS;
}

EXPORT void CALL GetKeys(int control,BUTTONS *pad) {
    memset(pad,0,sizeof(*pad));
    if(control)return;
    poll++;
    if((poll>=150&&poll<156)||(poll>=400&&poll<406))pad->START_BUTTON=1;
    if(poll>=210&&poll<390&&poll%4==0) {
        if(r16(LEVEL)<27)pad->D_DPAD=1;
        if(r16(LEVEL)>27)pad->U_DPAD=1;
    }
    if(poll<406||r16(LEVEL)!=27||r16(AREA)!=1||!r32(MARIO_OBJECT)||!r32(MARIO+0x90))return;
    unsigned timer=r32(TIMER);
    if(timer!=last_timer) {
        last_timer=timer;
        if(tick==160 && strcmp(mode,"normal"))place_on_slope();
        unsigned floor=r32(MARIO+0x68);
        fprintf(trace,"%u,%08x,%.9g,%.9g,%.9g,%.9g,%.9g,%d,%d,%d,%d\n",
                tick,r32(MARIO+12),read_float(MARIO+0x54),read_float(MARIO+0x3c),
                read_float(MARIO+0x40),read_float(MARIO+0x44),read_float(MARIO+0x70),
                (int16_t)r16(MARIO+0x2e),(int16_t)r16(floor+10),
                (int16_t)r16(floor+12),(int16_t)r16(floor+14));
        if(remaining==0 && fscanf(inputs,"%d,%d,%d,%d",&remaining,&buttons,&stick_x,&stick_y)!=4){
            remaining=1;buttons=stick_x=stick_y=0;
        }
        if(!strcmp(mode,"b-transfer"))buttons=(buttons&8)|(tick==226?0x4000:0);
        remaining--; tick++;
    }
    pad->B_BUTTON=(buttons&0x4000)!=0;
    pad->U_CBUTTON=(buttons&8)!=0;
    pad->X_AXIS=stick_x; pad->Y_AXIS=stick_y;
}

EXPORT m64p_error CALL PluginShutdown(void) {
    if(inputs)fclose(inputs);
    if(trace)fclose(trace);
    return M64ERR_SUCCESS;
}

EXPORT m64p_error CALL PluginGetVersion(m64p_plugin_type *t, int *v, int *av,
                                        const char **name, int *cap) {
    if (t) *t = M64PLUGIN_INPUT;
    if (v) *v = 0x100;
    if (av) *av = 0x020100;
    if (name) *name = "PSS braking replay";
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
