// How far upstream can the new departure at 1201 be reproduced?
// Vary the location of a previous turn or a supplied approach.
#include "../late-1042/search/motion.h"
constexpr float speed=329.7767333984375f;
struct Stats {
    int n=0,turn=0,hit=0;
    double miss=1e9;
    M first{},exit{};
    void test(M b,int d){
        n++;M m=b;
        for(int i=1;i<d;i++)if(frame(m))return;
        if(frame(m)!=1201||m.a!=20560)return;
        turn++;
        double diff=hypot(m.x+1468.10009765625,m.z+5324.58447265625);
        if(diff<miss){miss=diff;first=b;exit=m;}
        if(!diff)hit++;
    }
};
int main(){
    init();
    for(int w:{1135,1007,1204,1015,1014,1201,1191})printf("normal %d %d\n",w,ts[w].ang);
    for(int d=1;d<=5;d++){
        for(int w:{1015,1014,0}){
            Stats s;
            float z0=-5324.58447f+(speed+(d-1)*.5f)*d*cs(7290)*.99f;
            int lo=(z0-160)*2048,hi=(z0+80)*2048;
            auto &t=ts[w];
            if(w){
                lo=max(lo,min({t.v[0].z,t.v[1].z,t.v[2].z})*2048);
                hi=min(hi,max({t.v[0].z,t.v[1].z,t.v[2].z})*2048);
            }
            for(int j=lo;j<=hi;j++){
                float z=j/2048.f;
                float x=w?(50-t.o-t.z*z)/t.x:-1468.f+d*210;
                M b{x,-2000,z,-speed-d,7290,0};
                b.f=floorAt(b.x,b.y,b.z,b.y);
                if(!b.f||b.y< -3100||b.y> -2700)continue;
                s.test(b,d);
            }
            if(s.n){
                printf("d%d w%d n%d turned%d exact%d miss%.7f",d,w,s.n,s.turn,s.hit,s.miss);
                if(s.turn){s.first.print();s.exit.print();}
                puts("");
            }
        }
    }
}
