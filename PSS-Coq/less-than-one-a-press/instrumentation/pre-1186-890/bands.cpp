// Test the three-wall continuation from fixed positions at reached and supplied speeds.
#include "../late-1042/search/motion.h"
struct Contacts {
    bool outer=false, pair=false;
    void step(int,float,float,float,int,float,float) { outer=false; }
    void touch(int q,float r,int id,float,float,float) {
        if (q && r==50 && id==1034 && outer) pair=true;
        outer = q && r==50 && id==903;
    }
};

constexpr float target=320.2113037109375f;
constexpr int desired=-11646;

bool success(M m) {
    for(int j=1;j<=11;j++) {
        Contacts c;
        int w=frame(m,c);
        if(j==11) return w==-1 && c.pair;
        if(w!=(j==1 ? 1186 : j==4 ? 1041 : j==7 ? 1189 : 0)) return false;
    }
    return false;
}

void facings(M m) {
    int any=0, chain=0, pair=0, full=0, fixed=0;
    int intended[]={1186,1041,1189};
    for(int i=-32768;i<32768;i++) {
        M v=m;
        v.a=i;
        int turns=0;
        bool ordered=true;
        if(success(v)) {
            if(fixed<20) cout<<"Working yaw "<<i<<endl;
            ++fixed;
        }
        for(int j=1;j<=20;j++) {
            Contacts c;
            int w=frame(v,c);
            if(c.pair) {
                any++;
                if(w==-1) {
                    pair++;
                    if(ordered && turns==3) full++;
                }
                break;
            }
            if(w<0) break;
            if(w) {
                ordered=ordered && turns<3 && intended[turns]==w;
                if(++turns==3 && ordered) chain++;
            }
        }
    }
    cout<<"Speed "<<m.s<<" ordered turns "<<chain<<" pairs "<<any
        <<" paired exits "<<pair<<" ordered paired exits "<<full<<" fixed "<<fixed<<endl;
}

void speeds(M m) {
    // In this binade a binary32 step is exactly 1/32768.
    int first=-1;
    int lo=int(fabsf(m.s)*32768), hi=int(321*32768);
    int count=0;
    m.a=desired;
    for(int i=lo;i<=hi+1;i++) {
        m.s=-i/32768.f;
        bool ok=i<=hi && success(m);
        if(ok && first<0) first=i;
        if(!ok && first>=0) {
            cout<<"Band "<<first<<' '<<i-1<<' '<<first/32768.f<<' '<<(i-1)/32768.f<<endl;
            count+=i-first;
            first=-1;
        }
    }
    cout<<count<<" out of "<<hi-lo+1<<" fixed-facing speeds"<<endl;
}

int main() {
    init();
    cout<<setprecision(13);
    M m{2182.642333984375f,-2173.63134765625f,-4667.232421875f,-283.599609375f,-29084,1621};
    facings(m);
    m.s=-target;
    facings(m);
    assert(!success(m));
    m.a=desired;
    assert(success(m));
    m.s=-283.599609375f;
    speeds(m);
    M near{2012.4063720703125f,-2175.403076171875f,-4661.92578125f,-276.45068359375f,-16452,1621};
    facings(near);
    speeds(near);
    near.s=-target;
    facings(near);
    near.a=desired;
    assert(success(near));
    M upper{2050.531982421875f,-2175.08544921875f,-4663.193359375f,-target,desired,1621};
    assert(success(upper));
    upper.s=-283.599609375f;
    speeds(upper);
}
