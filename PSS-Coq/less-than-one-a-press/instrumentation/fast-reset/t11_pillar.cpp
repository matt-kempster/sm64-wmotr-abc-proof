// Mandatory split at the first airborne quarter reaching Z >= -3300.
// Floors 1410, 1417 and 1585 are all beyond the split. See t11-pillar.md.
#define T11_LIP_LIBRARY
#include "t11_lip.cpp"
namespace pillar {
using patch1033::B;
struct Region {B x,y,z;};

// Test all possible lists, including points whose truncated coordinate is
// on a 128-unit grid boundary. This check encloses the whole box per list.
template<class F> void lists(Region a,F accept) {
    assert(inrange(a.x.l,a.z.l)&&inrange(a.x.h,a.z.h));
    for(int i=cell(a.x.l);i<=cell(a.x.h);i++)
    for(int j=cell(a.z.l);j<=cell(a.z.h);j++)accept(grid[i+dim*j].w);
}
enum Verdict { never,maybe,always };
Verdict contact(Region a,Tri* t,float radius) {
    if(a.y.l>t->high||a.y.h<t->low)return never;
    B d=a.x*t->x+a.y*t->y+a.z*t->z+t->o;
    if(d.l>radius||d.h< -radius)return never;
    bool sure=a.y.l>=t->low&&a.y.h<=t->high&&d.l>=-radius&&d.h<=radius;
    B p=t->proj?a.z*(-1.f):a.x;
    for(int j=0;j<3;j++){
        B e=(B(t->h[j])-a.y)*t->du[j]-(B(t->u[j])-p)*t->dh[j];
        if(!t->pos)e=e*(-1.f);
        if(e.l>0)return never;
        if(e.h>0)sure=false;
    }
    return sure?always:maybe;
}
bool front(Region a,int id){
    assert(ts[id].x==0&&ts[id].y==0&&ts[id].z==-1&&ts[id].o==-3251);
    if(contact(a,&ts[id],50)!=always)return false;
    lists(a,[&](auto& v){assert(find(v.begin(),v.end(),&ts[id])!=v.end());});
    return true;
}
// Verify signs for any possible wall corrections, without assuming a
// single collision per probe or an ordering among triangles.
void signs(B x,int direction){
    Region a{x,{-4700,-2150},{-3417,-3112}};
    set<int> touched;
    lists(a,[&](auto& walls){
        for(auto t:walls)if(contact(a,t,50)!=never){
            touched.insert(t->id);
            assert(t->z<=0);
            assert(direction*t->x>=0);
        }
    });
    printf("X [%g,%g], dZ <= 0, dX sign %d or unrestricted if 0, candidates",x.l,x.h,direction);
    for(int id:touched)printf(" %d",id);
    puts("");
}
void check(){
    size_t maxList=0;
    for(auto &g:grid)maxList=max(maxList,g.w.size());
    assert(maxList<=64);
    printf("Largest grid wall list %zu\n",maxList);
    // Each coordinate addition is within +/-16384, so each vector
    // addition incurs <0.0007 positional error. Check a single quarter
    // and the first 78 quarters, including both body probes per update.
    assert((4*maxList+1)*.0007<.5);
    double error=(maxList*(78*2+2*20)+78)*.0007;
    // When the output X lies in [-5000,-4300], the preimages of all
    // probes are at most 116 + one quarter (<71) farther in X.
    signs({-5188,-4112},0);
    signs({-5117,-4895},-1);
    signs({-4658,-4183},1);
    // A launch at speed <=271.75, gain <=0.16 per update, first
    // rebound by q156. Distance from the broad takeoff envelope.
    for(int i=0;i<4096;i++)assert(hypot(double(sn(i*16)),double(cs(i*16)))<1.000005);
    assert((271.75+39*.16)*1.00001/4+.5<71);
    assert(78./4*(271.75+20*.16)*1.00001+116+error<
           hypot(420+4594,5695-3300));
    B z={-3300,-3229};
    for(int q=79;q<=156;q++){
        float t=741-18.75f*q;
        B y=B(-2406,-2385)+t;
        if(q<84){
            assert(front({{-4895,-4594},y+30,z},1374));
            continue;
        }
        assert(front({{-4895,-4658},y+150,z},1374));
        for(int j=-4658;j<-4588;j+=2){
            // The first probe on the east end may miss the common
            // diagonal. There dX>=0, hence the lower probe stays east.
            if(front({{float(j),float(j+2)},y+150,z},1374))continue;
            assert(front({{float(j),-4588},y+30,z},1388));
        }
    }
    puts("First Z >= -3300, X in [-5000,-4300] => Z <= -3229");
    puts("Excluded X in [-4895,-4594] through q83, [-4895,-4588] q84-156");
}
}
#ifndef T11_PILLAR_LIBRARY
int main(){init();pillar::check();}
#endif
