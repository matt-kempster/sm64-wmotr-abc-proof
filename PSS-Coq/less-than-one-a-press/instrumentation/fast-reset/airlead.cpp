// Invert the incoming air state one movement before landing on 1541/1220.
// Use ordinary binary32 gravity, one bounce, no lost air quarters.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Require assertions and ordinary binary32."
#endif
#define PIN_FEED_INVERSE_LIBRARY
#include "pin_feed_inverse.cpp"
namespace lead {
constexpr float Y=-1908.5018310546875f;
const Goal goal{{{1588,1593},Y,{-2696,-2694}},292.61474609375f,0,-23728,-23721,true};
I nil(){return I(1e6,-1e6);}
vector<I> dx(34,0),dz(34,0);
float vy(int j,int k){return max(-75.f,min(37.5f,2.f*j)-4*k);}
float advance(float h,int j,int n){
    for(int k=0;k<n;k++)for(int q=0;q<4;q++)h+=vy(j,k)*.25f;
    return h;
}
// At entry to this helper p is the position after a full air movement.
// A movement ends with the four air queries. Body pushes precede the
// first quarter, so the timer sees the position before undoing them.
Step reverse(Step p,int d,I lift,bool stop=false){
    for(int q=0;q<4;q++){
        assert(undo(p,30,50)&&undo(p,150,50));
        p.x=p.x-dx[d];p.z=p.z-dz[d];
        p.y=p.y-lift*.25f+I(-.002f,.002f);
    }
    if(!stop)assert(undo(p,30,24)&&undo(p,60,50));
    return p;
}
void timer(){
    auto p=goal.p;p.y={-1920,-1904};
    for(int i=0;i<4;i++){
        p=reverse(p,i,{-75.f,-75.f+4*(i+1)},true);
        printf("poll -%d",i+1);p.show();puts("");
        if(i<3)assert(undo(p,30,24)&&undo(p,60,50));
    }
    assert(p.x.l>=2277&&p.x.h<=3500&&p.y.l>=-7600&&p.y.h<=-1510&&
           p.z.l>=-2808&&p.z.h<=-970);
}
void cells(I range){
    int clocks=0,count=0;
    for(int j=1;j<=33;j++)for(int n=1;n+j<=33;n++){
        if(vy(j,n)>-75)continue;
        clocks++;
        auto p=goal.p;p.y=range;
        for(int i=0;i<n;i++)p=reverse(p,i,vy(j,n-1-i));
        int found=0;
        for(int id:supports(p,true)){
            auto &t=ts[id];
            int l=0,x0=10000,x1=-10000,z0=10000,z1=-10000;
            I H=nil();
            for(int x=int(p.x.l);x<=int(p.x.h);x++)
            for(int z=int(p.z.l);z<=int(p.z.h);z++)if(t.contains(x,z)){
                float h=t.floor(x,z);
                if(!p.y.meets(h)||!range.meets(advance(h,j,n)))continue;
                x0=min(x0,x);x1=max(x1,x);z0=min(z0,z);z1=max(z1,z);
                H=hull(H,h);l++;
            }
            if(!l)continue;
            printf("cell %d %d %d %d %d %d %d %.9f %.9f %d\n",j,n,id,x0,x1,z0,z1,H.l,H.h,l);
            found+=l;
        }
        if(found){printf("clock %d %d",j,n);p.show();puts("");}
        count+=found;
    }
    printf("clocks %d cells %d\n",clocks,count);
}
}
#ifndef PSS_AIRLEAD_LIBRARY
int main(int argc,char**argv){
    setup();
    using namespace lead;
    for(int i=0;i<34;i++){
        dx[i]=travel(true,goal,i,513*i);dz[i]=travel(false,goal,i,513*i);
    }
    assert(argc==1||argc==3);
    I y=argc==1?I(Y):I(stof(argv[1]),stof(argv[2]));
    assert(-1920<=y.l&&y.l<=y.h&&y.h<=-1904);
    timer();cells(y);
}
#endif
