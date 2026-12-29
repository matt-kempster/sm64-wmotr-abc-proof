// BBMaths' proposed target, for a low, stationary ground pound.
// Compare first overlap with immediate post-cutscene pickup geometry.
// No object scheduler or controller reachability is simulated here.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"

bool closeXZ(float dx,float dz){return sqrtf(dx*dx+dz*dz)<117.f;}
int early(M m){
    if(!closeXZ(m.x+6385,m.z-5770)||m.y>=-4370||m.y< -4424)return 0;
    float h;
    if(!floorAt(m.x,m.y,m.z,h)||h>=m.y)return 0;
    float roof=ceiling(m.x,m.z,h);
    int k=0;
    for(int i=1;i<=10;i++){
        m.y+=22-2*i;
        if(m.y+160>=roof||((!k||i<=k+2)&&m.y+160>=-4140))return 0;
        if(!k&&m.y>=-4370&&m.y<=-4150)k=i;
    }
    if(!k||k+12>15||m.y+160< -4165||m.y> -4115)return 0;
    return k;
}
void compare(const char*label,Case c){
    int hit=0,first[4]={};
    float lo=1e6,hi=-1e6;
    for(int x=1486;x<=1515;x++)for(int z=-2809;z<=-2760;z++){
        c.start.x=x;c.start.z=z;
        Search s;s.score(c);if(!s.over)continue;
        hit++;
        M m=s.close.snap.m;
        lo=min(lo,m.y);hi=max(hi,m.y);
        int k=early(m);
        first[k]++;
        if(x==1494&&z==-2786){
            printf("%s center k%d",label,k);m.print();puts("");
        }
    }
    printf("%s overlap %d other %d k1 %d k2 %d k3 %d height %.9g..%.9g\n",
        label,hit,first[0],first[1],first[2],first[3],lo,hi);
}
int main(){
    init();indexCeilings();
    for(int sx:{-1,1})for(int sz:{-1,1})for(int tick:{169434,169435}){
        float x=-6385+sx*tick/2048.f,z=5770+sz*tick/2048.f;
        assert(closeXZ(x+6385,z-5770)==(tick==169434));
        assert(early({x,-4424,z,0,0,0})==(tick==169434?3:0));
    }
    int n=0,strict=0,edge=0,inner=0;
    for(int x=-117;x<=117;x++)for(int z=-117;z<=117;z++){
        int d=x*x+z*z;
        assert(closeXZ(x,z)==(d<13689));
        edge+=d==13689;
        if(d>=13689)continue;
        n++;
        inner+=abs(x)<=82&&abs(z)<=82;
        for(int y=-4424;y< -4370;y++)
            strict+=early({float(x-6385),float(y),float(z+5770),0,0,0})>0;
    }
    printf("disk %d edge %d square %d low positions clear %d/%d\n",n,edge,inner,strict,n*54);
    assert(n==42969&&inner==27225&&edge==12&&strict==2320326);
    assert(early({-6385,-4390,5770,0,0,0})==1);
    assert(early({-6385,-4408,5770,0,0,0})==2);
    assert(!early({-6385,-4370,5770,0,0,0}));
    assert(!early({-6385,-4424-1/2048.f,5770,0,0,0}));
    assert(early({-6385,-4424,5770,0,0,0})==3);
    assert(!early({-6385,-4425,5770,0,0,0}));
    assert(early({-6385.662109375f,-4414.54052734375f,5769.24267578125f,0,0,0})==3);
    compare("freefall",{{1494,-2786,291.015625f,10,-23572,-3376},18,13344,11760,7904,12240});
    compare("aligned",{{1494,-2786,291.265625f,0,-23216,-3376},18,13344,11760,7904,12240});
    compare("low",{{1494,-2786,288.390625f,9.8125f,-23506,-1744},18,12800,11120,7856,13936});
}
