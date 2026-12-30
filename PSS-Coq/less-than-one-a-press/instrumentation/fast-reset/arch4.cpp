// Grounded quarter-step outer boxes for the four-return calculation.
// Run from corner-study. No points are supplied to a game or emulator.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"

namespace arch4 {
// Outside the map a wall query returns the input unchanged. Keep both
// that outcome and any corrections for the in-range part of the box.
void walls(Step& p, float y, float r){
    const float edge=nextafterf(8192.f,0.f);
    auto clip=[edge](I a){return I(max(a.l,-edge),min(a.h,edge));};
    Step w{clip(p.x),p.y,clip(p.z)};
    if(w.x.l>w.x.h || w.z.l>w.z.h)return;
    pushBox(w,y,r);
    p.x=hull(p.x,w.x);p.z=hull(p.z,w.z);
}
// First covering static floor in query order, before applying the
// vertical cutoff. Mixed or ambiguous cells stay available.
constexpr int side=8;
struct Cell { I y{1e6f,-1e6f}; };
static Cell first[16384/side][16384/side];
void indexFloors(){
    for(int x=-8191;x<=8191;x++)for(int z=-8191;z<=8191;z++){
        auto& y=first[(x+8192)/side][(z+8192)/side].y;
        for(auto t:grid[box(x,z)].f)if(t->contains(x,z)){
            y=hull(y,t->floor(x,z));
            break;
        }
    }
}
Step exits(Step w){
    const I empty(1e6f,-1e6f);
    Step out{empty,w.y,empty};
    auto key=[](float a){return (max(-8191,min(8191,int(a)))+8192)/side;};
    for(int i=key(w.x.l);i<=key(w.x.h);++i)
    for(int k=key(w.z.l);k<=key(w.z.h);++k){
        I y=first[i][k].y;
        if(y.l>y.h)continue; // no floor, ground movement stops
        if(int(w.y.l)>=y.h-78.f && w.y.h<=y.l+100.f)continue;
        float x=i*side-8192,z=k*side-8192;
        out.x=hull(out.x,I(max(x-1,w.x.l),min(x+side,w.x.h)));
        out.z=hull(out.z,I(max(z-1,w.z.l),min(z+side,w.z.h)));
    }
    return out;
}
void tile(const Tri& t,int x,int z,int n){
    const I empty(1e6f,-1e6f);
    Step p{empty,empty,empty};
    for(int u=x;u<x+n;u++)for(int v=z;v<z+n;v++){
        if(!inrange(u,v)||!t.contains(u,v))continue;
        // A query truncates each coordinate toward zero.
        p.x=hull(p.x,I(u-1,u+1));
        p.z=hull(p.z,I(v-1,v+1));
        p.y=hull(p.y,t.floor(u,v));
    }
    if(p.x.l>p.x.h)return;
    Step w=p;
    // Optional pre-motion correction. The last quarter keeps the last
    // support height and leaves the ground. Overshoot the speed range,
    // grant every direction and allow every hit to be skipped.
    walls(w,60,50);walls(w,30,24);
    w.x=w.x+I(-100,100);w.z=w.z+I(-100,100);
    walls(w,30,24);walls(w,60,50);
    printf("%d",t.id);
    Step e=exits(w);
    printf(",%d",t.y>=.98478f);
    for(auto a:{p.x,p.y,p.z,w.x,w.z,e.x,e.z})printf(",%.17g,%.17g",double(a.l),double(a.h));
    puts("");
}
}
#ifndef PSS_ARCH4_LIBRARY
int main(int argc,char**argv){
    setup();
    arch4::indexFloors();
    int n=argc>1?atoi(argv[1]):64;
    assert(16<=n&&n<=256);
    puts("floor,flat,x_lo,x_hi,y_lo,y_hi,z_lo,z_hi,out_x_lo,out_x_hi,out_z_lo,out_z_hi,exit_x_lo,exit_x_hi,exit_z_lo,exit_z_hi");
    for(auto& t:ts){
        if(t.y<=.01f||t.id==1652||t.id==1653)continue;
        int x=8192,X=-8192,z=8192,Z=-8192;
        for(auto v:t.v){
            x=min(x,v.x);X=max(X,v.x);z=min(z,v.z);Z=max(Z,v.z);
        }
        for(int a=x;a<=X;a+=n)for(int b=z;b<=Z;b+=n)arch4::tile(t,a,b,n);
    }
}
#endif
