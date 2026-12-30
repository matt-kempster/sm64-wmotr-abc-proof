// Backward search for the measured JP rebound on 1585. Use the original
// flight's post-bounce state, not its earlier launch point or inputs.
#define PSS_LATEALT_LIBRARY
#include "latealt.cpp"
#include "aimturn.h"
namespace launch1585 {
using late::none;
using late::unite;
using lift::clip;
constexpr float sx=-6819.f,sy=-4155.064453125f,sz=-497.40478515625f;
constexpr int yaw=-4384;
constexpr float speed=259.492950439453125f;


constexpr int N=160,S=32,K=16384/S;
int pos(int a){return (a+8192)/S;}
I range(int i){float u=(i*S-8192);return I(u-1,u+S);}
bool valid(Step p){return p.x.l<=p.x.h&&p.y.l<=p.y.h&&p.z.l<=p.z.h;}
void crop(Step&p){
    p.x=clip(p.x,{-8191.9995f,8191.9995f});p.z=clip(p.z,{-8191.9995f,8191.9995f});
}
I span(int i){return {float(i-(i<=0)),float(i+(i>=0))};}
// Cover every static last-support query, including triangles overlapped
// by others. Ignore list priority at the support. Use the clipped query
// only as a necessary condition for the final greater-than-100 drop.
struct Tile{int id; Step b;};
vector<Tile> tiles;
struct Dest{int count=0;float lo=1e5f,hi=-1e5f;};
Dest top[K*K];
void build(){
    int surfaces=0;
    for(auto &t:ts)if(t.id&&t.y>.01&&t.high> -8100){
        int x0=8191,z0=8191,x1=-8191,z1=-8191;
        for(auto p:t.v){
            x0=min(x0,p.x);z0=min(z0,p.z);
            x1=max(x1,p.x);z1=max(z1,p.z);
            assert(p.y<=7035);
        }
        surfaces++;
        for(int i=pos(x0);i<=pos(x1);i++)for(int j=pos(z0);j<=pos(z1);j++){
            int l=i*S-8192,r=j*S-8192;
            Step b=none;
            for(int x=max(l,x0);x<=min(l+S-1,x1);x++)
            for(int z=max(r,z0);z<=min(r+S-1,z1);z++)if(t.contains(x,z)){
                float y=t.floor(x,z);
                unite(b,{span(x),y,span(z)});
                for(auto u:grid[box(x,z)].f)if(u->contains(x,z)){
                    if(t.id==u->id){
                        auto &h=top[i*K+j];h.count++;h.lo=min(h.lo,y);h.hi=max(h.hi,y);
                    }
                    break;
                }
            }
            if(valid(b))tiles.push_back({t.id,b});
        }
    }
    for(auto d:top)assert(d.count<=S*S);
    assert(surfaces==465);
    fprintf(stderr,"%d supports %zu tiles\n",surfaces,tiles.size());
}
// Check that both wall passes at contact, the preceding full-air
// quarter and the optional frame body polls can only push east. Use
// the established wall inverse to cover all possible query inputs.
void local(){
    Step p{sx,{sy-79.02f,sy},sz};
    auto check=[&](int up,int r,bool force=false){
        alt::back(p,up,r);

        for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
        for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
            bool solid=false;
            for(auto t:grid[i+dim*j].w){
                if(p.y.l+up>t->high||p.y.h+up<t->low)continue;
                assert(t->x==1&&t->y==0&&t->z==0&&t->o==6869);
                if(force && t->id==779 && t->low<=p.y.l+up&&t->high>=p.y.h+up){
                    solid=true;
                    I y=p.y+up,u=p.z*(-1);
                    for(int k=0;k<3;k++){
                        I side=(t->h[k]-y)*t->du[k]-(t->u[k]-u)*t->dh[k];
                        assert(t->pos&&side.h<=0);
                    }
                }
            }
            if(force)assert(solid);
        }
    };
    check(30,50);check(150,50);
    p.z=sz-cs(yaw)*speed*.25f+I(-.002f,.002f);
    p.x=p.x-sn(yaw)*speed*.25f+I(-.002f,.002f);
    p.y=p.y+I(17.998f,18.752f);
    check(30,24);check(60,50);
    Step end=p;
    check(30,50);check(150,50,true);
    // Raw x<-6919 is too far west: neither probe can push it,
    // and the last quarter moves farther west, outside both radii.
    // Otherwise the previous upper probe forces x>=-6819, or it
    // is already east of that. Later probes can only move east.
    I z0=sz-cs(yaw)*speed*.25f+I(-.002f,.002f);
    assert(sn(yaw)*speed< -100 && int(z0.l)==-556 && int(z0.h)==-556);
    float h=1e6f;
    for(int x=-6819;x<=int(end.x.h);x++){
        float a,b;assert(floorAt(x,end.y.l,-556,a)==1585);
        assert(floorAt(x,end.y.h,-556,b)==1585&&a==b);
        h=min(h,a);
    }
    assert(h== -4149.48876953125f);
}
// Enclose the possible takeoff heights via monotone
// binary32 additions with the tighter predecessor bound from local().
float fall(float h,int n,int q){
    for(int i=1;i<=n;i++)for(int j=1;j<=(i==n?q:4);j++)
        h+=max(-18.75f,1.f-i);
    return h;
}
I window(int n,int q){
    float a=-8192,b=8192;
    for(int j=0;j<32;j++){
        float m=(a+b)*.5f;
        if(fall(m,n,q)<-4168.241f)a=m;else b=m;
    }
    float c=-8192,d=8192;
    for(int j=0;j<32;j++){
        float m=(c+d)*.5f;
        if(fall(m,n,q)>sy)d=m;else c=m;
    }
    return {a,d};
}
Step drop(Step p){
    Step out=none;
    crop(p);
    if(!valid(p))return out;
    for(int i=pos(int(p.x.l));i<=pos(int(p.x.h));i++)
    for(int j=pos(int(p.z.l));j<=pos(int(p.z.h));j++){
        auto t=top[i*K+j];
        // Highest priority triangle guaranteed accepted everywhere?
        // If so, it must at least be low enough to permit a drop.
        if(t.count==S*S&&t.hi<=p.y.l+76&&t.lo>=p.y.h-99.98f)continue;
        unite(out,{clip(p.x,range(i)),p.y,clip(p.z,range(j))});
    }
    return out;
}
// Entire last quarter. Grant every direction, even if slide yaw and
// facing could not differ that far. Includes ground wall passes.
Step edge(Tile t,I y,float cap){
    Step p=t.b;p.y=clip(p.y,y);
    float r=(cap+1)*.25f+.05f;
    p.x=p.x+I(-r,r);p.z=p.z+I(-r,r);crop(p);
    pushBox(p,30,24);crop(p);
    pushBox(p,60,50);return drop(p);
}

constexpr float minY=-4168.241f;
struct Vec { I x=0,z=0; };
Vec components[N+1];
void compute(){
    for(int r=0;r<=N;r++){
        I x=late::empty,z=x;
        for(int a=-32768;a<32768;a+=16){
            int d=max(0,aimturn::distance(a)-15);
            auto w=aimturn::for_delta(r,d);
            if(w.hi<w.lo)continue;
            I v(w.lo-.001,w.hi+.001);
            x=hull(x,v*sn(a));z=hull(z,v*cs(a));
        }
        components[r]={x*.25f+I(-.002f,.002f),z*.25f+I(-.002f,.002f)};
    }
}
// Each compulsory timer poll happens at terminal velocity. Compute
// this common suffix just once per final quarter. For the earlier 30
// movements grant every floor, all stick directions and no bonks.
Step undo(Step p,int q,int r,int j,bool timer){
    Vec v=components[r];
    for(int i=0;i<(r?4:q);i++){
        alt::back(p,30,50);alt::back(p,150,50);
        p.x=p.x-v.x;p.z=p.z-v.z;
        p.y=p.y+min(18.75f,float(j-1))+I(-.002f,.002f);
        crop(p);if(!valid(p))return none;
    }
    if(timer&&!alt::nearby(p))return none;
    alt::back(p,30,24);alt::back(p,60,50);crop(p);
    return p;
}
Step cut(Step a,Step b){return {clip(a.x,b.x),clip(a.y,b.y),clip(a.z,b.z)};}
struct Summary{Step a=none,b=none;int count=0;vector<Step> region;};
struct Test {
    Step launch=none;
    int hits=0,through=0;map<int,Summary> by;
};
Test trial(int n,int q,Step p){
    Test test;
    if(!valid(p))return test;
    for(int j=min(n,30);j>=1&&valid(p);j--)p=undo(p,q,n-j,j,false);
    p.y=clip(p.y,window(n,q));
    if(!valid(p))return test;
    test.launch=p;
    double cap=aimturn::for_delta(n,0).hi;
    for(auto t:tiles)if(t.b.y.meets(p.y)){
        test.hits++;
        auto g=edge(t,p.y,cap);
        if(!valid(g))continue;
        test.through++;
        g=cut(g,p);
        if(!valid(g))continue;
        auto &r=test.by[t.id];
        t.b.y=g.y;
        unite(r.a,t.b);unite(r.b,g);r.count++;
        r.region.push_back(t.b);
    }
    return test;
}
void go(FILE *out){
    setup();alt::indexBlocks();aimturn::build(N);local();build();compute();
    vector<vector<Step>> suffix(5,vector<Step>(N+1,none));
    for(int q=1;q<=4;q++){
        suffix[q][0]={sx,{minY,sy},sz};
        for(int r=0;r<N-30;r++){
            auto p=suffix[q][r];suffix[q][r+1]=valid(p)?undo(p,q,r,31,true):none;
        }
    }
    puts("air_updates,rebound_q,last_support,tiles,x0,x1,y0,y1,z0,z1,exit_x0,exit_x1,exit_z0,exit_z1,speed_lo,speed_hi");
    if(out)fprintf(out,"air_updates,rebound_q,last_support,x0,x1,y0,y1,z0,z1\n");
    long total=0,edgeHits=0,hits=0;set<int> ids;
    #pragma omp parallel for ordered schedule(dynamic) num_threads(3)
    for(int i=0;i<(N-18)*4;i++){
        int n=19+i/4,q=1+i%4;
        auto t=trial(n,q,suffix[q][max(0,n-30)]);
        #pragma omp ordered
        {
            total+=t.hits;edgeHits+=t.through;
            if(n==40&&q==2)for(int l:{1220,1541})assert(t.by.count(l));
            for(auto &p:t.by){
                const auto &r=p.second;
                if(out)for(auto a:r.region)
                    fprintf(out,"%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",
                            n,q,p.first,a.x.l,a.x.h,a.y.l,a.y.h,a.z.l,a.z.h);
                hits+=r.count;ids.insert(p.first);
                printf("%d,%d,%d,%d",n,q,p.first,r.count);
                late::print(r.a);
                auto w=aimturn::for_delta(n,0);
                printf(",%.9g,%.9g,%.9g,%.9g,%.9f,%.9f\n",r.b.x.l,r.b.x.h,r.b.z.l,r.b.z.h,w.lo,w.hi);
            }
        }
    }
    fprintf(stderr,"tile timings after y %ld after edge %ld after position %ld supports %zu\n",total,edgeHits,hits,ids.size());
}
}
#ifndef AIMLAUNCH_LIBRARY
int main(int argc,char **argv){
    FILE *out=argc>1?fopen(argv[1],"w"):nullptr;
    assert(argc==1||out);launch1585::go(out);
    if(out)assert(fclose(out)==0);
}
#endif
