// Test the preceding 1014 turn from the 1205 offset or from nearby
// points on the road. Continue through 1201 with no change of facing.
#include "../late-1042/search/motion.h"
constexpr float endSpeed=333.7767333984375f;
struct Score{
    long n=0,t=0,ok=0;
    double miss=1e9;
    M from{},at{},goal{};
    void run(M m,int d){
        n++;
        M b=m;
        for(int k=1;k<d;k++)if(frame(m))return;
        if(frame(m)!=1014||m.a!=7290)return;
        t++;M p=m;
        if(frame(m)||frame(m)||frame(m)||frame(m)!=1201||m.a!=20560)return;
        double dist=hypot(m.x+1468.10009765625,m.z+5324.58447265625);
        if(dist<miss){miss=dist;from=b;at=p;goal=m;}
        if(dist==0)ok++;
    }
};
int main(){
    init();
    for(int w:{1195,1205,1008})printf("normal %d %d incoming %d\n",w,ts[w].ang,s16(2*ts[w].ang-17692));
    for(int j=1;j<=3;j++)for(int w:{1205,0}){
        Score r;
        for(int i=-4417*2048;i<=-4136*2048;i++){
            float z=i/2048.f;
            auto &p=ts[1205];
            float x=w?(50-p.o-p.z*z)/p.x:-812-j*310;
            M m{x,-1900,z,endSpeed+j,17692,0};
            m.f=floorAt(x,m.y,z,m.y);
            if(!m.f||m.y< -3200||m.y> -2800)continue;
            r.run(m,j);
        }
        printf("%d %d n%ld t%ld exact%ld %.7f",w,j,r.n,r.t,r.ok,r.miss);
        if(r.t&&r.miss<1e9){r.from.print();r.at.print();r.goal.print();}
        puts("");
    }
}
