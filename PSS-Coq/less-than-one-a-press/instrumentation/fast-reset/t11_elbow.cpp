// Last Z >= -1824 crossing before air quarter 128 or the rebound.
// Read with t11_tunnel, t11_pillar and docs/t11-corners.md.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace elbow {
using namespace pillar;
int cells=0;
bool covered(Region p,int lo,int hi){
    bool ok=true;
    lists(p,[&](auto& ws){
        bool hit=false;
        for(auto t:ws)if(t->id==lo||t->id==hi)
            for(int dy:{30,150})hit|=contact({p.x,p.y+dy,p.z},t,50)==always;
        ok&=hit;
    });
    return ok;
}
void fill(Region p,int lo,int hi){
    cells++;
    if(covered(p,lo,hi))return;
    B* var=&p.x;
    for(auto v:{&p.y,&p.z})if(v->h-v->l>var->h-var->l)var=v;
    float a=var->l,b=var->h;
    assert(a<b);
    float cut=min((a+b)*.5f,nextafterf(b,-INFINITY));
    var->h=cut;fill(p,lo,hi);
    var->l=nextafterf(cut,INFINITY);var->h=b;fill(p,lo,hi);
}
void inner(Region a,Tri* t){
    if(contact(a,t,50)==never)return;
    B* v=a.z.h-a.z.l>a.y.h-a.y.l?&a.z:&a.y;
    float b=v->h;
    assert(v->l<b);
    float cut=min((v->l+b)*.5f,nextafterf(b,-INFINITY));
    v->h=cut;inner(a,t);
    v->l=nextafterf(cut,INFINITY);v->h=b;inner(a,t);
}
void run(){
    // Air-quarter endpoints j and j+1 with X_j > -5026, X_(j+1)
    // <= -5026, both Z >= -1824. Before or at q128 the road
    // requires a body-corrected X <= -5845. A bounce on q127
    // or q128 is itself on the road.
    constexpr double d=70,budget=118;
    assert((271.75+39*.16)*1.00001/4+.01<d);
    assert(-5026+budget+d<=-4838);
    assert(-5026-budget-d>=-5214);
    // j >= 92 by the approach. j <= 117 by the remaining X.
    assert(91*d+budget<hypot(427+4838,5704-1824));
    assert(10*d+budget<5845-5026);
    assert(hypot(427+4838,5704+1000)>117*d+budget);
    assert(-2385+741-18.75*92< -3300);
    assert(-2406+741-18.75*118> -4065);
    // Both air probe pairs, any body probes between them, and
    // all preimages under a shared 116 budget fit in this region.
    // A crossing pair has Z_j < 1000 and Z_(j+1) < 1188.
    Region R={{-5332,-4720},{-4065,-3150},{-1942,1306}};
    set<int> ids;
    for(int z=-1942;z<=1306;z+=32){
        Region r{R.x,R.y,{float(z),float(z+32)}};
        lists(r,[&](auto& ws){
            for(auto t:ws)if(contact(r,t,50)!=never){
                ids.insert(t->id);
                assert(!t->y&&((t->x==1&&!t->z&&t->o==5026)||
                               (t->z==-1&&!t->x&&t->o==-1778)));
            }
        });
    }
    printf("contacts");
    for(int id:ids)printf(" %d",id);
    puts("");
    // Any air contact sets X >= -4976 or Z <= -1828.
    // If neither occurs, both air probes tested the same coordinates.
    // Front square and side square extend through their shared corner.
    fill({{-5214,-5026},{-4065,-3300},{-1824,-1728}},768,769);
    fill({{-5076,-4976},{-4065,-3300},{-1778,1188}},756,763);
    printf("paired air coverage %d cells\n",cells);
    // Extend t11_tunnel's positive-push check west of the mouth.
    // For an output X in [-5916,-5845], the previous endpoint,
    // any intermediate body queries and both air probes fit here.
    Region mouth={{-6104,-4838},{-4100,-2100},{-2012,-1636}};
    lists(mouth,[&](auto& ws){
        for(auto t:ws)if(contact(mouth,t,50)!=never){
            assert(t->z<=.028f);
            if(t->z>0)assert(hypot(t->x,t->z)>.999f);
        }
    });
    assert(116*.028/.999+.5<4);
    // If output Z > -1773, all air probes have Z > -1777.
    // Near the western corner the front wall can only return
    // Mario to Z <= -1828. The other possible contact is the side.
    Region inside={{-6012,-5728},{-4065,-3150},
                   {nextafterf(-1777,INFINITY),-1519}};
    lists(inside,[&](auto& ws){
        for(auto t:ws)
            if(t->id!=758&&t->id!=770&&t->id!=768&&t->id!=769)
                inner(inside,t);
    });
    for(int id:{758,770})assert(ts[id].x==-1&&ts[id].y==0&&ts[id].z==0&&ts[id].o==-5845);
    fill({{-5895,-5845},{-4065,-3300},{-1773,-1636}},758,770);
    printf("with inner corner %d cells\n",cells);
    // Hence X_(j+1) < -5076 and Z_(j+1) > -1728.
    // If Z_j >= -1778, X_j >= -4976. Otherwise both axes
    // must change by >50. All possible pushes in this pair are
    // toward increasing X or decreasing Z. Neither crossing fits.
    assert(5076-4976>d&&2*50*50>d*d);
}
// Compare actual binary32 floor heights with the road projection for
// every integer column of every static support. Live-floor selection
// can only remove candidates from this table.
void columns(){
    long long n=0;
    double gain=-1e6,loss=-1e6;
    for(const auto& t:ts)if(t.y>.01f&&live(t.id)){
        int xl=8192,xh=-8192,zl=8192,zh=-8192;
        for(auto v:t.v){xl=min(xl,v.x);xh=max(xh,v.x);zl=min(zl,v.z);zh=max(zh,v.z);}
        for(int z=zl;z<=zh;z++){
            double plane=-4490+(3047-z)*456./4825;
            for(int x=xl;x<=xh;x++)if(t.contains(x,z)){
                double h=t.floor(x,z);
                n++;
                if(t.id==1410||t.id==1417||t.id==1585)gain=max(gain,h-plane);
                loss=max(loss,plane-h);
            }
        }
    }
    printf("live columns %lld rebound excess %.9f trigger deficit %.9f\n",n,gain,loss);
    assert(gain<.01&&loss<2905./4825+.01);
    // 26 movements at four quarters, with Y in (-8192,0).
    assert(.01+.01+104*ldexp(1.,-12)<.1);
}
}
int main(){
    init();
    elbow::columns();
    fflush(stdout);
    elbow::run();
}
