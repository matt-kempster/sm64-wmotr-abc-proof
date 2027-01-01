// Ground velocity and yaw compression at the floor 1033 targets.
// All controls are raw full-strength sticks in the existing PSS calculator.
#define QUARTER85_LIBRARY
#include "t11_quarter85.cpp"

namespace aliases {
using namespace flight;
int countoffsets=0;
constexpr int yaw=-13863;
constexpr int base=3157;
void controls() {
    int largest=0,previous=0,allow=0;
    for(int sy=-32768;sy<=32767;sy++){
        int n=0;int d=nearest(base,sy,landingCamera,n);
        bool ok=false;
        for(int k=3152;k<=3167;k++)ok|=pad.count(s16(k+sy-landingCamera));
        assert(ok==(n==0));
        if(ok){countoffsets++;previous=0;}
        else ++previous;
        largest=max(largest,previous);
        if((-13872<=sy&&sy<=-13857)||sy==-14480) {
            auto [x,y]=pad.at(s16(d+sy-landingCamera));
            printf("stored %d camera %d raw %d %d relative %d equivalent %d\n",sy,landingCamera,x,y,d,ok);
            if(sy!=-14480)allow+=ok;
        }
    }
    printf("offsets %d / 65536 covered, max missing run %d, same facing range %d / 16\n",countoffsets,largest,allow);
}
bool equal(Motion a,Motion b){
    return a.vx==b.vx&&a.vz==b.vz&&a.s==b.s&&a.yaw==b.yaw;
}
void check() {
    int echoes=0,extra=0;
    float dxmin=1000,dxmax=-1000,dzmin=1000,dzmax=-1000;
    for(int slice=-2;slice<100;slice++){
        float speed=slice==-2?268.1954345703125f:slice==-1?268.20782470703125f:268.246978759765625f+slice/32768.f;
        auto t=middle::cell(speed);
        auto v=slide303(t,base,1.f);
        assert(v.yaw==-13800);
        for(int a=-13872;a<=-13857;a++){
            auto q=t;q.a=a;
            assert(sn(a)==sn(yaw)&&cs(a)==cs(yaw));
            for(int d=3152;d<=3167;d++)assert(equal(slide303(q,d,1.f),v));
        }
        // Equal post-slide vector, speed and yaw force |face - yaw| <= 512.
        int count=0;
        for(int a=(v.yaw-512)&~15;a<=v.yaw+512;a+=16){
            auto q=t;q.a=a;
            for(int d=-32768;d<32768;d+=16){
                auto w=slide303(q,d,1.f);
                if(w.vx!=v.vx||w.vz!=v.vz||w.s!=v.s)continue;
                for(int j=a;j<a+16;j++){
                    if(abs(v.yaw-j)>512)continue;
                    q.a=j;
                    if(equal(slide303(q,d,1.f),v)){
                        if(a!=-13872||d!=3152)extra++;
                        count++;
                    }
                }
                q.a=a;
            }
        }
        assert(count>=16);echoes+=count;
        auto h=ts[1033].y;
        float x=h*(v.vx*.25f),z=h*(v.vz*.25f);
        dxmin=min(dxmin,x);dxmax=max(dxmax,x);dzmin=min(dzmin,z);dzmax=max(dzmax,z);
    }
    printf("102 speeds, matching heading / full turn bins %d, additional %d\n",echoes,extra);
    auto t=middle::cell(268.25f);
    float x0=t.x-1/64.f+dxmin,x1=t.x+1/64.f+dxmax;
    float z0=t.z-1/32.f+dzmin,z1=t.z+1/32.f+dzmax;
    printf("q1 X %.9f %.9f Z %.9f %.9f\n",x0,x1,z0,z1);
    // No contact at the beginning of the update, or on its first quarter,
    // for any elevated handoff in the tested interval.
    using patch1033::B;
    using patch1033::Position;
    float ceilingY=-2263.9736328125f;
    B ys{t.y,ceilingY};
    Position pre{{t.x-1/64.f,t.x+1/64.f},ys,{t.z-1/32.f,t.z+1/32.f}};
    Position post{{x0,x1},ys,{z0,z1}};
    for( auto p:{pre,post} ){
        for(auto up:{30,60})assert(p.probe(up,up==30?24:50,65536,true));
        for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
            for(int k=int(ys.l);k<=100;k++){
                float h;int f=floorAt(x,k,z,h);
                bool start=x==680;
                assert(f==(start?1033:1029));
                if(start)assert(h==t.y);else assert(h+100.f>=ceilingY&&h<t.y);
                assert(ceilingY+160.f<ceiling(x,z,h));
            }
        }
    }
    printf("elevated Y [%.9f,%.9f] first ground quarter reaches same support\n",t.y,ceilingY);
    for(int x=int(x0);x<=int(x1);x++)for(int z=int(z0);z<=int(z1);z++){
        float h;int f=floorAt(x,t.y,z,h);
        printf("cell %d %d f %d Y %.9f step limit %.9f\n",x,z,f,h,h+100);
        for(auto a:grid[box(x,z)].f)if(a->contains(x,z))printf(" f %d %.9f\n",a->id,a->floor(x,z));
    }
}
}
int main(int argc,char**argv){
    assert(argc==2);init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    aliases::controls();aliases::check();
}
