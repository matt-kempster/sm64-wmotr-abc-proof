// Geometry only. Recheck candidates with short1191.py before interpreting them.
#include "../late-1042/search/motion.h"

struct Contacts {
    bool pair=false, previous=false;
    void step(int,float,float,float,int,float,float) { previous=false; }
    void touch(int q,float r,int w,float,float,float) {
        if (previous && q && r==50 && (w==1034 || w==1038)) pair=true;
        previous=q && r==50 && w==903;
    }
};

static double distance5057(const M &m) {
    return hypot(m.x-1899.43042,m.z+5802.00293);
}

static bool setup(M &s) {
    s.f=floorAt(s.x,-2100,s.z,s.y);
    return s.f>=1450 && s.f<=1550;
}

// At fixed positive incoming speed and facing, try the previous -7408 correction
// after two updates without a turn. Keep only nearby one-update 1189/90 exits.
static void corrected(float speed) {
    int first=0, exits=0, pairs=0, drops=0;
    for (int x=1320;x<=1460;++x)
    for (int z=-6320;z<=-6000;++z) {
        M b{float(x),0,float(z),speed,19774,0};
        if (!setup(b)) continue;
        M m=b;
        int wall=frame(m);
        if (wall!=1191 && wall!=1192) continue;
        ++first;
        if (frame(m)!=0 || frame(m)!=0) continue;
        if (m.x<1600 || m.x>1800 || m.z< -5700 || m.z> -5400) continue;
        m.a=-7408;
        int w=frame(m);
        if (w!=1189 && w!=1190) continue;
        ++exits;
        if (distance5057(m)>45) continue;
        M t=m;
        for (int j=1;j<=4;++j) {
            Contacts c;
            int hit=frame(t,c);
            if (c.pair) {
                ++pairs;
                if (t.x>=919 && hit==-1 && t.s>0) {
                    if (++drops<=3) {
                        printf("via %d",wall); b.print();
                        printf(" exit %d",w); m.print();
                        printf(" drop %d",j); t.print(); puts("");
                    }
                }
            }
            if (hit<0) break;
        }
    }
    printf("corrected v=%.6f starts=%d exits=%d pairs=%d drops=%d\n",
           speed,first,exits,pairs,drops);
}

// Supply a negative-speed precursor. All subsequent turns use the road model.
static void coast(float speed,bool high=false) {
    int first=0, sector=0, pairs=0, drops=0;
    double closest=1e9;
    M precursor{}, exit{};
    for (int x=high?1470:1400;x<=(high?1552:1575);x+=3)
    for (int z=high?-6010:-6080;z<=(high?-5800:-5820);z+=5) {
        M b{float(x),0,float(z),speed,0,0};
        if (!setup(b)) continue;
        for (int a=high?-9000:-8352;a<=(high?-7320:-6768);a+=(high?24:16)) {
            b.a=s16(2*ts[1191].ang-a);
            M m=b;
            int wall=frame(m);
            if (wall!=1191 && wall!=1192) continue;
            ++first;
            for (int n=1;n<=12;++n) {
                Contacts c;
                int w=frame(m,c);
                if (c.pair) {
                    ++pairs;
                    if (m.x>=919 && w==-1 && m.s>0) ++drops;
                }
                if (w<0) break;
                if ((w==1189 || w==1190) && m.s>0 && m.a>=-14592 && m.a<=-13984) {
                    ++sector;
                    if (distance5057(m)<closest) {
                        closest=distance5057(m);
                        precursor=b;
                        exit=m;
                    }
                }
            }
        }
    }
    printf("coast v=%.6f starts=%d sector=%d pairs=%d drops=%d\n",
           speed,first,sector,pairs,drops);
    if (sector) {
        printf("closest %.6f",closest); precursor.print();
        printf(" =>"); exit.print(); puts("");
    }
}

int main() {
    init();
    corrected(318.780700684f);
    corrected(320.780700684f);
    coast(-289.08380127f);
    coast(-320.780700684f);
    coast(-395.f,true);
}
