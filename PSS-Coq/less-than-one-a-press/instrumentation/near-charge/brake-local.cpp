// Finite static C-up braking samples near T11. See brake-local.md.
#include "../late-1042/search/motion.h"

constexpr int horizon = 240;
bool near(float x, float z) {
    return (x-993)*(x-993)+(z+5614)*(z+5614) <= 2400*2400;
}
bool ordinary(int f) {
    return f >= 683 && f < 1651 && f != 868 && ts[f].low < 0;
}

// Ground movement while braking. Carry glancing contacts through the
// fourth quarter, terminate on a last-quarter bonk, floor loss or drop.
bool brake(M &m) {
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    float h;
    int f = floorAt(m.x,m.y,m.z,h);
    if (!ordinary(f) || !near(m.x,m.z) || fabsf(m.s)<=.4f) return false;
    auto &t=ts[f];
    m.s += m.s<0 ? .4f : -.4f;
    if (t.y<.9998477f) {
        int d = abs(int(s16(t.ang-m.a)));
        m.s += (d<0x4000 ? 5.3f : -5.3f)*sqrtf(t.x*t.x+t.z*t.z);
    }
    float vx = m.s*sn(m.a), vz = m.s*cs(m.a);
    int w=0;
    for (int q=1;q<=4;++q) {
        float x=m.x+ts[f].y*(vx*.25f), z=m.z+ts[f].y*(vz*.25f);
        wall(x,m.y+30,z,24,q);
        w=wall(x,m.y+60,z,50,q);
        f=floorAt(x,m.y,z,h);
        if (!ordinary(f) || m.y>h+100 || !near(x,z)) return false;
        m.x=x; m.y=h; m.z=z; m.f=f;
    }
    if (!w) return true;
    int d = abs(int(s16(ts[w].ang-m.a)));
    return d>=0x2aaa && d<=0x5555;
}

struct Result {
    long long tested=0, reached=0, kept=0;
    float best=0, best3=0;
    int n=0, streak=0;
    M start{},end{};
    void sample(M m) {
        ++tested;
        int run=0,longest=0;
        M src=m;
        for (int j=1;j<=horizon && brake(m);j++) {
            float a=fabsf(m.s);
            if (a>best) {
                best=a; n=j; start=src; end=m;
            }
            if (a>309) ++run; else run=0;
            longest=max(longest,run);
            if (j>=3) best3=max(best3,a);
        }
        reached+=longest>0;
        kept+=longest>=3;
        streak=max(streak,longest);
    }
};

int main() {
    init();
    set<int> faces;
    map<int,Result> out;
    for (int f=683;f<1651;++f) {
        auto &t=ts[f];
        if (!ordinary(f) || t.y<=.01f || t.y>=.9998477f) continue;
        set<int> yaws;
        for (int a=-32768;a<32768;a+=256) yaws.insert(a);
        for (int d : {-16384,16384}) for (int u=-256;u<=256;u+=16)
            yaws.insert(s16(t.ang+d+u));
        for (int i=0;i<=8;i++) for (int j=0;j<=8-i;j++) {
            float x=(i*t.v[0].x+j*t.v[1].x+(8-i-j)*t.v[2].x)/8.f;
            float z=(i*t.v[0].z+j*t.v[1].z+(8-i-j)*t.v[2].z)/8.f;
            if (!near(x,z)) continue;
            float y=t.floor(int(x),int(z)), height;
            if (floorAt(x,y,z,height)!=f) continue;
            float a=x, b=z;
            wall(a,y+60,b,50,0);
            wall(a,y+30,b,24,0);
            if (floorAt(a,y,b,height)!=f) continue;
            faces.insert(f);
            for (int yaw:yaws) for (int speed:{35,131,300,305,309,-35,-131,-300,-305,-309})
                out[speed].sample({x,y,z,float(speed),yaw,f});
        }
    }
    printf("faces %zu",faces.size());
    for (int f:faces) printf(" %d",f);
    puts("");
    for (auto &[speed,r]:out) {
        printf("%d %lld %lld %lld %d %.9g %.9g %d",speed,r.tested,r.reached,r.kept,r.streak,r.best,r.best3,r.n);
        r.start.print(); r.end.print(); puts("");
    }
}
