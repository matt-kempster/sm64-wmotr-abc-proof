// Source-branch audit of the archived q84 plan. No ROM, game run or state input.
#define CLOCK_LIBRARY
#include "t11-clock.cpp"
namespace clocktest {
struct Track:Costs {
    int i=0,face=0;
    void touch(int q,float radius,int id,float x,float z,float y){
        double old=total;
        Meter::touch(q,radius,id,x,z,y);
        int diff=abs(int(s16(ts[id].ang-face)));
        if(!q)printf("move %d body radius %.0f wall %d cost %.9f\n",i,radius,id,total-old);
        else printf("move %d probe %d radius %.0f wall %d normal %d face %d delta %d cost %.9f\n",
            i,q,radius,id,ts[id].ang,face,diff,total-old);
        assert(!q||diff<=0x6000);
        assert(i<=34);
    }
};
int readStick(int key,int cam,int face){
    auto [u,v]=pad.at(key);
    float x=raw(u),y=raw(v),m=sqrtf(x*x+y*y);
    assert(m>=64);
    x*=64.f/m;y*=64.f/m;
    assert(angle(-y,x)==key);
    return s16(key+cam-face);
}
void audit(bool arc){
    P p=cheaper();
    if(arc)p.d={0,2188,2243,2389,2394,2649,2725,2979,3302,3907,4376,5079,6219,7031,8342,9332,10404,11845,12628,13630,13782,14330,14678,-8058,-4952,6569,7848,12300,12244,12375,13321,11435,11368,11543,11499,11162,10776,11381,8407,9129,6968,8793,7944,5943,6597,5461,3637,5992,3925,1500,2549,-1229,-212,728,505,1412,1592,3273,2874,0};
    auto start=[&](float speed){
        M m=middle::cell(speed);
        m.x+=p.i/16384.f;m.z+=p.j/2048.f;
        assert(m.f==1033&&ts[m.f].floor(m.x,m.z)==m.y);
        return m;
    };
    Run orig,r;
    M old=start(arc?268.84356689453125f:268.90f),m=start(arc?268.84356689453125f:268.89971923828125f);
    int key=s16(p.h.g+stored-landingCamera);
    assert(readStick(key,landingCamera,stored)==p.h.g);
    printf("start");m.print();printf(" ground stick (%d,%d) camera %d turn %d\n",
        pad.at(key).first,pad.at(key).second,landingCamera,p.h.g);
    assert(exitAt(old,slide303(old,p.h.g,1.f),orig.m));
    assert(exitAt(m,slide303(m,p.h.g,1.f),r.m));
    printf("exit q4");r.m.print();puts("");
    Track meter{};
    float smallest=INFINITY;
    int count=0;
    for(int i=1;i<=58;i++){
        float h;
        int f=floorAt(r.m.x,r.m.y,r.m.z,h);
        assert(f);
        if(!live(f)){smallest=min(smallest,r.m.y-h);count++;}
        int cam=flight::ref[i-1].camera;
        int d=readStick(s16(p.d[i]+orig.m.a-cam),cam,r.m.a);
        assert(orig.step(i,p.d[i]));
        float s=r.m.s;
        s-=.35f;s+=1.5f*cs(d);s-=1.f;
        meter.i=i;meter.face=i<51?s16(int(r.m.a+512.f*sn(d))):r.m.a;
        assert(r.step(i,d,meter));
        assert(r.m.s==s&&r.m.a==meter.face);
        assert((i<51?r.ff==0:r.ff==51)&&meter.total<=116);
        if(i==34) {
            assert(r.b==34&&r.quarter==1&&r.bounce.f==1417&&r.vy==37.5f);
            printf("rebound");r.m.print();printf(" normal %.9f vy %.2f cost %.9f\n",ts[1417].y,r.vy,meter.total);
        }
        if(i==49||i==50){
            float h;int f=floorAt(r.m.x,r.m.y,r.m.z,h);
            assert(f);
            printf("after %d floor %d gap %.6f\n",i,f,r.m.y-h);
        }
    }
    assert(r.atFreefall==778&&smallest>=2048&&count);
    printf("death-plane samples %d smallest gap %.6f\n",count,smallest);
    int good=0;double far=0;
    for(int j=0;j<4096;j++){
        Run t=r;Costs meter59{};
        assert(t.step(59,j*16,meter59)&&meter59.count==0&&hit(t,true));
        assert(live(r.m.f)&&live(t.m.f));
        float y=t.m.y,dx=t.m.x+6385,dz=t.m.z-5770;
        float radius=sqrtf(dx*dx+dz*dz);
        far=max(far,double(radius));good++;
        int k=y+20>=-4370?1:y+38>=-4370?2:3;
        if(!j){
            printf("before Z");t.m.print();printf(" radius %.8f rise %d sample %d feet %.6f\n",radius,k,k+12,y+110);
        }
    }
    printf("bins %d worst rounded radius %.9f\n",good,far);
}
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    for(bool arc:{false,true})clocktest::audit(arc);
}
