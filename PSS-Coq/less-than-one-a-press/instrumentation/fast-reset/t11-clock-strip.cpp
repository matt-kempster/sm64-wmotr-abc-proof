// Refine the last strip of the 1393 east diagonal for the q84 predecessor.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace finalstrip {
using namespace pillar;
long long cells=0;
constexpr double limit=15367.9;
double plane(double x,double z){return 266*(x+4588)-154*(z+3251);}
void split(Region a){
    cells++;
    if(plane(a.x.h,a.z.l)<-limit||plane(a.x.l,a.z.h)>-15300)return;
    bool ready=true;
    lists(a,[&](auto& ws){
        bool any=false;
        for(auto t:ws)for(int k:{30,150}){
            auto c=contact({a.x,a.y+k,a.z},t,50);
            if(c==never)continue;
            assert(t->id==1390||t->id==1392);
            any|=c==always;
        }
        ready&=any;
    });
    if(ready)return;
    B* u=&a.x;
    for(auto w:{&a.y,&a.z})if((w->h-w->l)/(w==&a.y?30000.:1.)>u->h-u->l)u=w;
    assert(u->h>u->l);
    float h=u->h,cut=min(nextafterf(h,-INFINITY),(u->l+h)*.5f);
    u->h=cut;split(a);u->l=nextafterf(cut,INFINITY);u->h=h;split(a);
}
void check(){
    static_assert(-2398.22+741-18.75*85>-3252&&-2394.35+741-18.75*85<-3246);
    split({{-4658,-4588},{-3252,-3246},{nextafterf(-3201.f,INFINITY),-3181}});
    printf("cells %lld covered diagonal strip [%.6f,-15300]\n",cells,-limit);
}
}
int main(){init();finalstrip::check();}
