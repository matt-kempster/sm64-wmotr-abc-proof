// Width of the passage before the first ordinary impact.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace tunnel {
using namespace pillar;
using patch1033::Position;
long long cells=0;
constexpr int xcut=-5845;
void bounds(){
    // If the first crossing ends inside the target X strip, the
    // preimages of the quarter and its body probes fit in this box.
    Region region{{-6033,-4838},{-4100,-2100},{-2012,-1636}};
    lists(region,[&](auto& ws){
        for(auto t:ws)if(contact(region,t,50)!=never){
            assert(t->z<=.028f);
            if(t->z>0)assert(hypot(t->x,t->z)>.999f);
        }
    });
    assert(116*.028/.999+.5<4);
    for(int id:{768,769})
        assert(ts[id].x==0&&ts[id].y==0&&ts[id].z==-1&&ts[id].o==-1778);
    // The first possible crossing in this strip is after q91.
    assert(91./4*(271.75+32*.16)*1.00001+116+2<hypot(420+5026,5695-1824));
    assert(-2385+741-18.75*92<=-3350&&-2406+741-18.75*128>=-4065);
}
// A mandatory front contact sets Z to at most -1828, apart from
// positive pushes. Even a full budget cannot add four units.
bool shut(Position p,int up){
    bool sure=true;
    lists({p.x,p.y,p.z},[&](auto& ws){
        bool hit=false;
        for(auto t:ws)if(t->id==768||t->id==769)
            hit|=contact({p.x,p.y+up,p.z},t,50)==always;
        sure&=hit;
    });
    return sure;
}
void frontCheck(Position p){
    cells++;
    Position a=p;
    if(shut(p,150))return;
    assert(a.probe(150,50,65536));
    if(a.z.h< -1828)return;
    a.z.l=max(a.z.l,-1828.f);
    a.z.h=min(a.z.h,-1728.f);
    a.x.l=max(a.x.l,p.x.l-117);
    a.x.h=min(a.x.h,p.x.h+117);
    if(a.x.l>a.x.h||a.z.l>a.z.h)return;
    if(shut(a,30))return;
    assert(a.probe(30,50,65536));
    if(a.z.h< -1824||a.x.h<xcut||a.x.l> -5026)return;
    B* var=&p.x;
    if(p.z.h-p.z.l>p.x.h-p.x.l)var=&p.z;
    if(p.y.h-p.y.l>4*(var->h-var->l))var=&p.y;
    if(var->h-var->l<.03&&p.x.l!=p.x.h)var=&p.x;
    if(var->h-var->l<.03&&p.x.l==p.x.h){
        printf("unresolved X %.6f %.6f Y %.6f %.6f Z %.6f %.6f to X %.6f %.6f Z %.6f %.6f\n",p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h,a.x.l,a.x.h,a.z.l,a.z.h);
        fflush(stdout);abort();
    }
    float right=var->h;
    var->h=(var->l+var->h)*.5f;
    if(var->h==right)var->h=nextafterf(right,-INFINITY);
    frontCheck(p);
    var->l=nextafterf(var->h,INFINITY);var->h=right;
    frontCheck(p);
}
}
int main(){
    init();
    tunnel::bounds();
    for(auto x:{patch1033::B(-5962,nextafterf(-5845,-INFINITY)),patch1033::B(-5845,-5026),patch1033::B(nextafterf(-5026,INFINITY),-4909)})
      tunnel::frontCheck({x,{-4065,-3350},{-1828,-1749}});
    printf("%lld front cells\n",tunnel::cells);
}
