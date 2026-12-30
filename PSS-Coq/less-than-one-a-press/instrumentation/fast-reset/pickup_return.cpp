// Resolve a specific outer box from pickup1585.cpp. This is a second
// visit only. Supply the rebound, the missing box and the enabled star.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Keep assertions and strict float arithmetic"
#endif

namespace revisit {
constexpr float x=-6385.f;
float straight(float s,float z){
    for(int j=0;j<14;j++){
        s-=.35f;s+=1.5f;s-=1.f;
        for(int q=0;q<4;q++)z+=s*.25f;
    }
    return z;
}
bool insideStar(M m){
    float dx=m.x+6385,dz=m.z-5770;
    return sqrtf(dx*dx+dz*dz)<117 && m.y+160>=-4165 && m.y<=-4115;
}
Air start(float s,float z){
    float h;
    int f=floorAt(x,-4400,z,h);
    assert(f==1585);
    return {{x,h,z,s,0,f},37.5f,0,40,40};
}
// A less delicate second target. Enumerate integer horizontal positions,
// integer speeds and every indicated 16-unit facing bin. Check every air
// step, including the timer. This is not a continuous-box certificate.
void gridCheck(){
    int tested=0,success=0;
    float maxr=0,minY=1e6,maxY=-1e6;
    for(int i=-6425;i<=-6345;i++)for(int j=2920;j<=2980;j++)
    for(int speed=197;speed<=201;speed++)for(int yaw=-64;yaw<=64;yaw+=16){
        float h;int f=floorAt(i,-4400,j,h);
        tested++;
        if(f!=1585)continue;
        Air a{{float(i),h,float(j),float(speed),yaw,f},37.5f,0,40,40};
        for(int n=1;n<=14;n++){
            if(a.test(0)!=1)break;
            if(!insideStar(a.m))continue;
            assert(n==14);
            success++;
            minY=min(minY,a.m.y);maxY=max(maxY,a.m.y);
            maxr=max(maxr,hypotf(a.m.x+6385,a.m.z-5770));
            break;
        }
    }
    fprintf(stderr,"grid %d/%d max_r %.9f Y %.9f..%.9f\n",success,tested,maxr,minY,maxY);
    assert(success==tested);
}
int follow(float s,float z,bool print){
    auto a=start(s,z);
    auto show=[&](int n){
        if(print)printf("%d,%.12f,%.12f,%.12f,%.12f,%.12f,%d,%d\n",
          n,a.m.x,a.m.y,a.m.z,a.m.s,a.vy,a.m.f,insideStar(a.m));
    };
    show(0);
    for(int n=1;n<=14;n++){
        int result=a.test(0);
        if(result!=1){fprintf(stderr,"stop %d on %d xyz %.6f %.6f %.6f\n",
            result,n,a.m.x,a.m.y,a.m.z);return -1;}
        show(n);
        if(n==14)assert(a.m.x==x&&a.m.z==straight(s,z));
        if(insideStar(a.m))return n;
    }
    return 0;
}
}
#ifndef PSS_PICKUP_RETURN_LIBRARY
int main(){
    using namespace revisit;
    init();indexCeilings();
    // Last representable Z in query 3004. At the next query the
    // same arc is already below the star on movement fourteen.
    float z=nextafterf(3005.f,0.f);
    assert(start(190,z).m.y+161>=-4325 && start(190,3005).m.y+161< -4325);
    // Exact monotone straight-Z recurrence. Bracket the first crossing
    // of the near edge. Confirm the adjacent speeds with the static map.
    float lo=135,hi=200;
    while(nextafterf(lo,hi)<hi){
        float m=(lo+hi)*.5f;
        if(straight(m,z)>5653)hi=m;else lo=m;
    }
    fprintf(stderr,"speeds %.12f %.12f Z %.12f %.12f\n",lo,hi,straight(lo,z),straight(hi,z));
    puts("n,x,y,z,speed,vy,floor,contact");
    assert(follow(lo,z,false)==0);
    assert(follow(hi,z,true)==14);
    assert(follow(hi,3005,false)==0);
    gridCheck();
}
#endif
