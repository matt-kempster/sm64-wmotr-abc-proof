// Necessary conditions for the last regular freefall into the 1033 patch.
// Freefall can ignore a head-on lower hit after a failed ledge check.
// Do not reuse the airborne butt-slide wall rejection for that probe.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Keep assertions and normal binary32 arithmetic.
#endif
#define TWIN1510_LIBRARY
#include "twin1510.cpp"

namespace fall1033 {
using namespace twin;
const twin::Test goal={{{680.3255615234375f,680.3568115234375f},-2348.819091796875f,
                  {-5775.45703125f,-5775.39453125f}},{268,269},-13872,-13857};
const I depths[]={{0,14},{14,50},{50,70},{70,79.02f}};

// Require aligned slide velocity only at touchdown.
Vec motion(int r){
    I v=goal.speed+I(-.16f,2.86f)*float(r)+I(-.001f,.001f);
    I side=r?I(-10,10):I(0);
    int a=goal.a0;
    I slack(-.002f,.002f);
    return {(v*sn(a)+side*sn(a+16384))*.25f+slack,
            (v*cs(a)+side*cs(a+16384))*.25f+slack};
}

// In the freefall pass, keep every lower hit. The upper probe still has priority when
// both collide. No upper bonk can be erased except by a landing
// on that same final movement. Hold the facing and allow independent
// forward and sideways inputs. No >30 timer test applies in freefall.
V reverse(int q,int n,I fall,I depth,int end,bool ledge){
    int k=0;
    auto p=goal.goal;p.y=p.y-depth;
    V v={p};
    for(int r=0;r<end;r++){
        auto dir=motion(r);
        I dy=I(r)-fall;
        dy.l=max(dy.l,-18.75f);dy.h=max(dy.h,-18.75f);
        for(int i=0;i<(r?4:q);i++){
            float tol=k<4?.8f:4.f;
            if(ledge)v=full(full(v,30,50,tol,0,0),150,50,tol,goal.a0,goal.a1,r>0);else v=twin::air(v,k,r,goal.a0,goal.a1);
            V tmp;
            for(auto u:v){
                u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
                crop(u);if(!valid(u))continue;
                if(i+1<(r?4:q)&&!freeAir(u))continue;
                insert(tmp,u);
            }
            ++k;
            v=tmp;
            if(i+1==(r?4:q)){
                v=full(full(v,30,24,k<4?.8:4,0,0),60,50,k<4?.8:4,0,0);
                if(r+1<n){
                    tmp.clear();for(auto u:v)if(freeAir(u))insert(tmp,u);
                    v=tmp;
                }
            }
            if(v.empty())return {};
            if(v.size()>24)v={hull(v)};
        }
    }
    return v;
}

void check(){
    setup();alt::indexBlocks();launch1585::build();
    for(int a=goal.a0;a<=goal.a1;a++){
        assert(sn(a)==sn(goal.a0)&&cs(a)==cs(goal.a0));
        assert(sn(a+16384)==cs(a)&&cs(a+16384)==-sn(a));
    }
    // This projection describes quarters *if* the nine-move cut is
    // reached. We do not assume the air-slide cut for freefall.
    double gain=1e9;
    for(int r=9;r<=34;r++){
        auto d=motion(r);
        gain=min(gain,d.z.l-2.*d.x.h);
    }
    assert(gain>139);
    printf("conditional only: gain %.6f per quarter, if P >10550 then >%.6f at 35\n",
           gain,10550+104*gain);
    // The first pass is a comparison with slide-style wall handling.
    // Only the second pass models the freefall lower-only exception.
    for(bool ledge:{false,true})for(int n=1;n<=7;n++){
        int boxes=0,drops=0,hits=0;
        set<pair<int,int>> phases;
        map<int,set<pair<int,int>>> columns;
        Step h=none;set<int> ids;
        for(int q=1;q<=4;q++)for(auto d:depths)
        for(auto p:reverse(q,n,I(n-1),d,n,ledge)){
            boxes++;unite(h,p);
            if(!canDrop(p))continue;
            drops++;
            V candidates;
            for(auto z:full(full({p},60,50,2,0,0),30,24,2,0,0)){
                float b=(goal.speed.h+2.86f*n+1.f)*.25f+.05f;
                z.x=z.x+I(-b,b);z.z=z.z+I(-b,b);insert(candidates,z);
            }
            auto before=full(full(candidates,30,24,2,0,0),60,50,2,0,0);
            for(auto z:before)insert(candidates,z);
            for(auto s:candidates)for(const auto &t:tiles)if(valid(cut(s,t.b))){
                phases.insert({q,int(d.l)});
                if(ids.insert(t.id).second){
                    printf(" first tile q%d depth from %.2f id%d",q,d.l,t.id);
                    cut(s,t.b).show();puts("");
                }
                // Test integer containment and the exact binary32 height
                // on one support column, with its actual floor selection.
                Step b=cut(s,t.b);
                for(int x=int(b.x.l);x<=int(b.x.h);++x)
                for(int z=int(b.z.l);z<=int(b.z.h);++z){
                    if(!ts[t.id].contains(x,z))continue;
                    float y=ts[t.id].floor(x,z),selected;
                    if(y<b.y.l||y>b.y.h)continue;
                    if(floorAt(float(x),y,float(z),selected)==t.id)
                        columns[t.id].insert({x,z});
                }
                ++hits;
            }
        }
        printf("lower %d freefall n%d boxes %d drops %d hits %d",ledge,n,boxes,drops,hits);
        if(valid(h))h.show();
        for(int f:ids)printf(" %d",f);
        for(auto [q,d]:phases)printf(" q%d depthFrom%d",q,d);
        puts("");fflush(stdout);
        for(int id:ids){
            Step support=none;
            for(auto [x,z]:columns[id])
                unite(support,{float(x),ts[id].floor(x,z),float(z)});
            printf("support %d exact columns %zu",id,columns[id].size());
            if(valid(support))support.show();
            puts("");
        }
        if(!ledge||n<7)assert(!hits);
        else assert((ids==set<int>{1507,1508}));
    }
}
}
int main(){fall1033::check();}
