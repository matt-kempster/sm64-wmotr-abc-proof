// Freeze the cheaper q84 program and scan every binary32 incoming speed
// still possible at its starting point. Keep the camera sequence and
// raw controls through movement 58 independent of the realized facing.
#define CLOCK_LIBRARY
#include "t11-clock.cpp"
namespace clocktest {
Turns fixed;
bool try58(float speed,P p,bool rawInput,Run& r,double& cost){
    M q=middle::cell(speed);q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    Costs m{};
    if(!exitAt(q,slide303(q,p.h.g,1.f),r.m))return false;
    for(int i=1;i<=58;i++){
        int d=rawInput?s16(fixed[i]+flight::ref[i-1].camera-r.m.a):p.d[i];
        auto old=m.total;
        if(!r.step(i,d,m)||m.total>116||(i==22&&m.total!=0)||(i>34&&m.total!=old))return false;
        if(i==34&&(r.b!=34||r.quarter!=1||r.bounce.f!=1417))return false;
        if(i==51&&(r.ff!=51||!live(r.atFreefall)))return false;
        if(r.m.z>=5653)return false;
    }
    cost=m.total;
    return true;
}
int finalBins(const Run&r,double &worst){
    int n=0;worst=0;
    for(int j=0;j<4096;j++){
        auto t=r;Costs m{};
        if(!t.step(59,j*16,m)||m.total||!hit(t,true))continue;
        worst=max(worst,hypot(t.m.x+6385.,t.m.z-5770.));n++;
    }
    return n;
}
void scan(){
    P p=cheaper();
    p.d={0,2188,2361,2505,2394,2589,2518,2982,3305,3910,4444,5079,6219,7031,8342,9332,10404,11703,12743,13254,14236,14331,14821,-7673,-5304,6555,7880,12424,11766,13196,12741,11867,12293,12428,10715,10871,11033,10133,8696,9079,6309,7849,7591,6232,6181,5558,3990,5898,4345,1894,3126,-1978,1668,1413,1445,1685,1556,2218,2773,0};
    p.j=41;float ceiling=268.840576171875f;
    test(ceiling,p,true);
    M q=middle::cell(ceiling);
    q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    Run r;assert(exitAt(q,slide303(q,p.h.g,1.f),r.m));
    for(int i=1;i<=58;i++){
        fixed[i]=s16(p.d[i]+r.m.a-flight::ref[i-1].camera);
        assert(pad.count(fixed[i]));
        assert(r.step(i,p.d[i]));
    }
    for(bool mode:{false,true}){
        int n=0,prefix=0;
        float first=INFINITY;
        for(float v=268.812896728515625f;v<=ceiling;v=nextafterf(v,INFINITY)){
            n++;Run u;double a,z;
            if(!try58(v,p,mode,u,a))continue;
            prefix++;
            int c=finalBins(u,z);
            if(c){
                first=v;
                printf("raw %d speeds %d prefixes %d first %.15f bins %d radius %.9f wall %.9f\n",mode,n,prefix,v,c,z,a);
                break;
            }
        }
        fflush(stdout);
        assert(first==ceiling&&prefix==1);
        for(float v:{first}){
            int seen=0,npass=0,nall=0;double wall=0,rad=0;
            map<tuple<float,float,float,float,int,float>,pair<int,double>> cache;
            for(int x=-256;x<=256;x++)for(int z=-64;z<=64;z++){
                Run t;double a;
                P alt=p;alt.i=x;alt.j=z;
                if(!try58(v,alt,mode,t,a))continue;
                seen++;
                auto k=make_tuple(t.m.x,t.m.y,t.m.z,t.m.s,t.m.a,t.vy);
                if(!cache.count(k)){
                    double w;
                    int count=finalBins(t,w);
                    cache[k]={count,w};
                }
                auto [c,w]=cache[k];
                if(!c)continue;
                npass++;nall+=c==4096;rad=max(rad,w);wall=max(wall,a);
            }
            assert(npass==94&&nall==94);
            printf("speed %.15f prefixes %d positions %d robust %d distinct endpoints %zu radius %.9f wall %.9f\n",v,seen,npass,nall,cache.size(),rad,wall);
            fflush(stdout);
        }
    }
}
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    clocktest::scan();
}
