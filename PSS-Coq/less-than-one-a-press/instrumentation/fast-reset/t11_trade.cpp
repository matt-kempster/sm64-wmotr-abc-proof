// Translate RailLip's airborne travel requirement to an incoming speed.
// Only the threshold is independent of the direction. Every cell uses the
// same steering input for crossing 1033 and determining the launch speed.
#define T11_LIP_LIBRARY
#include "t11_lip.cpp"

namespace trade {
using namespace lip;
double need;
void visit(State p){
    if(p.speed.l>=record)return;
    ++nodes;
    auto [vx,vz]=p.slide();
    if(norm(vx,vz).h<need||stays(p)){closed++;return;}
    auto u=p.speed,v=p.mag;
    auto d=p.d;
    float r=(u.h-u.l)*3.f;
    float s=.1f*u.h*v.h*min(1.f,(d.b-d.a)*.0016f);
    float m=.08f*u.h*(v.h-v.l);
    float cut=.5f*(u.h+u.l),half=.5f*(v.h+v.l);
    auto speedSplit=[&]{
        if(cut>=u.h)cut=nextafterf(u.h,-INFINITY);
        visit({{u.l,cut},d,v});visit({{nextafterf(cut,INFINITY),u.h},d,v});
    };
    if(r>=max(s,m)&&cut>u.l&&cut<u.h)return speedSplit();
    if(s>=m&&d.a!=d.b){
        int k=(d.a+d.b)/2;
        visit({u,dir(d.a,k),v});visit({u,dir(k+1,d.b),v});return;
    }
    if(v.l<half&&half<v.h){
        visit({u,d,{nextafterf(half,INFINITY),v.h}});visit({u,d,{v.l,half}});return;
    }
    if(u.l<u.h)return speedSplit();
    if(v.l<v.h){
        visit({u,d,v.h});visit({u,d,v.l});return;
    }
    record=u.l;possible=p;
}
void bound(double required,float upper=256){
    need=required;
    record=upper+1;nodes=closed=0;
    visit({{246.806182861328125f,upper},dir(0,4095),{0,1}});
    const auto &p=possible;
    assert(record<=upper);
    M q=start; q.s=record;
    auto v=slide303(q,16*p.d.a,p.mag.l);
    assert(p.speed.h==p.speed.l&&p.d.a==p.d.b&&p.mag.l==p.mag.h&&v.s>=need);
    printf("launch >= %.5f first unresolved arrival %.12f bin %d magnitude %.9f launch %.12f nodes %lld closed %lld\n",
           need,record,16*p.d.a,p.mag.l,v.s,nodes,closed);fflush(stdout);
}
}
#ifndef T11_TRADE_LIBRARY
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    lip::run(lip::dir(173,173),1);
    assert(lip::record>269.625f);
    // Lower endpoints rounded down from necessary::solve, gate 1, e=80.
    for(double required:{252.10635,252.78521,247.09066,253.28047})trade::bound(required);
}
#endif
