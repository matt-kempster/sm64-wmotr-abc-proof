// Simultaneous test of the 1033 takeoff, q84 corner, q133 rebound,
// freefall on movement 51 and a low pickup following movement 59.
// The raw control comparison borrows camera angles only through movement 58.
#define T11_BEND_LIBRARY
#include "t11_bend.cpp"
namespace clocktest {
using namespace bend;
using P=bend::Plan;
P cheaper(){
    P p;p.h={3034};p.i=-256;p.j=64;
    p.d={0,2442,2310,1248,2820,2822,2838,2829,3173,3608,4411,6025,6251,6788,8344,10407,11203,11573,11814,12043,12869,14230,14325,-9049,-5462,6712,9112,11332,12026,13517,13223,11780,12523,11960,11803,11208,11317,10246,8665,9032,7672,8825,5973,4265,5525,4985,5111,5176,4136,2517,2964,-1448,4762,1173,-1799,2811,4331,-3753,2011,0};
    return p;
}
P route(){
    P p;p.h={4816};p.i=-256;p.j=64;
    p.d={0,1218,1383,1585,1832,2133,2499,3071,3480,4122,4883,5716,6821,7771,8955,10060,11100,12548,12849,13537,14046,14580,13685,-8665,-8029,8105,9354,12232,11969,11316,11475,11507,11536,11218,11229,11253,11085,11278,9571,9519,8333,8067,6854,7328,5998,5191,4286,3294,3209,3123,3121,2097,-1196,1792,436,-1398,2279,1029,1877,2257};
    return p;
}
int stick(int i,int d,int a,int camera){
    int changes=0;
    int projected=nearest(d,a,camera,changes);
    if(changes)printf("different bin %d request %d actual %d\n",i,d,projected);
    auto [u,v]=pad.at(s16(projected+a-camera));
    float x=raw(u),y=raw(v),m=sqrtf(x*x+y*y);
    assert(m>=64);
    x*=64.f/m;y*=64.f/m;
    int actual=s16(angle(-y,x)+camera-a);assert(projected==actual);
    printf("pad %d %d %d camera %d yaw %d turn %d\n",i,u,v,camera,a,actual);
    return actual;
}
void test(float speed,P p,bool project){
    center=middle::cell(speed);auto q=center;
    q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    assert(q.f==1033&&ts[q.f].floor(q.x,q.z)==q.y);
    printf("start");q.print();puts("");
    if(project)p.h.g=stick(0,p.h.g,stored,landingCamera);
    Run r;Costs meter{};meter.detail=true;
    assert(exitAt(q,slide303(q,p.h.g,1.f),r.m));
    printf("depart");r.m.print();puts("");
    for(int i=1;i<=58;i++){
        if(project)p.d[i]=stick(i,p.d[i],r.m.a,flight::ref[i-1].camera);
        double old=meter.total;
        assert(r.step(i,p.d[i],meter));assert(meter.total<=116);
        if(i>34)assert(old==meter.total);
        assert(r.m.z<5653);
        if(i==21||i==22||i==34||i>=47){
            float h;int f=floorAt(r.m.x,r.m.y,r.m.z,h);
            assert(f);
            printf("air %d",i);r.m.print();printf(" gap %.9f corrections %.8f\n",r.m.y-h,meter.total);
        }
    }
    assert(r.b==34&&r.quarter==1&&r.bounce.f==1417);
    assert(r.ff==51&&live(r.atFreefall));
    printf("first freefall %d floor %d\n",r.ff,r.atFreefall);
    int hits=0;double peak=0;
    for(int j=0;j<4096;j++){
        auto t=r;Costs m{};int d=j*16;
        if(!t.step(59,d,m)||m.total!=0||!hit(t,true))continue;
        double radius=hypot(t.m.x+6385.,t.m.z-5770.);
        peak=max(peak,radius);hits++;
        if(d==0||d==(p.d[59]&~15)){
            printf("air 59 bin %d",d);t.m.print();printf(" radius %.9f\n",radius);
        }
    }
    printf("full-stick bins %d/4096 max successful radius %.9f\n",hits,peak);
    assert(hits==4096);
}
}
#ifndef CLOCK_LIBRARY
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    for(bool raw:{false,true})clocktest::test(269.94f,clocktest::route(),raw);
    for(bool raw:{false,true})clocktest::test(268.90f,clocktest::cheaper(),raw);
}
#endif
