// Price the portal separately when the final crossing is on q112..116.
// Follow the 1033 trajectory model of t11-window.md.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace portal {
using namespace pillar;
template<class F> void wallSet(Region r, F test) {
    set<int> wall;
    lists(r,[&](auto& ws){
        for(auto t:ws)if(contact(r,t,50)!=never){
            if(!wall.insert(t->id).second)continue;
            test(t);
        }
    });
    for(int id:wall)printf(" %d",id);
    puts("");
}
void check(){
    // m85..86 are in move 22. Through q116, all raw travel is
    // westward and downhill. The bound on speed used here exceeds
    // the largest compared launch plus 29 gains.
    assert(271.75+29*.16<277);
    for(int a=-7680-7*512;a<=-6209+7*512;a++){
        assert(cs(a)>0&&sn(a)<0&&-sn(a)<.89);
        if(a>=-7680&&a<=-6209)assert(4*49.99/cs(a)>235);
    }
    assert(4588+31*.25*277*.89+118<6650);
    assert(4570-118>=4452&&-3262-118>=-3380&&-1824+118<=-1706);
    // Any other wall with a west component is a pillar diagonal.
    Region pre{{-6650,-4452},{-3810,-3000},{-3380,-1706}};
    // Start with q86 for the latest m and credit each further
    // quarter before testing contacts. Allow 118 correction and
    // rounding once. Minimum Z progress improves as yaw increases.
    double zlo=-3380;
    for(int q=86;q<116;q++){
        int d=(q+3)/4-22;
        for(int a=-7680-d*512;a<=-6209+d*512;a++)
            assert(cs(a)>=cs(-7680-d*512));
        if(q>86)zlo+=.25*(235-2.86*d)*cs(-7680-d*512)-.01;
        float zmin=q>=108?-2579:q>=106?-2640:-3380;
        assert(zlo>=zmin);
        printf("Quarter %d Z lower %.3f possible walls",q,zlo);
        wallSet({pre.x,{-2399+741-18.75f*q+30,-2394+741-18.75f*q+150},{zmin,-1706}},[](auto t){
            if(t->x>=0||t->id==770||t->id==758)return;
            double norm=hypot(t->x,t->z);
            assert(-t->x<.86684*norm&&abs(t->z)<.49860*norm);
        });
    }
    // 758 and 770 require Z at least -1778 up to small outward slack.
    for(int id:{758,770})for(float lo=-3810;lo<=-3115;lo+=.125){
        Region r{{-6650,-4452},{lo,lo+.125f},{-3380,-1778.1f}};
        assert(contact(r,&ts[id],50)==never);
    }
    // If any earlier portal push occurs, the subsequent retreat
    // below -1824 requires at least 43 of straight uphill correction.
    assert(-1778.1-118>=-1897&&-1778.1-43-2> -1824);
    printf("After an early portal, walls");
    wallSet({pre.x,pre.y,{-1897,-1706}},[](auto t){assert(t->z>=0||t->x==0);});
    // At the crossing itself, W must exceed 5845. The probes
    // before it all lie within the 116 allowance of that endpoint.
    Region att{{-6650,-5727},{-3810,-3000},{-1942,-1636}};
    printf("On crossing, walls");
    wallSet(att,[](auto t){
        assert(t->z<=0);
        if(t->x<0)assert(t->id==770||t->id==758);
    });
    // The first possible portal correction on t cannot move W
    // from below 5845. Any raw point that might try this move must
    // have Z above -1778.1, W at least 5794.9. Only front walls
    // and the portal can act there, and 768 is mandatory.
    // If W starts lower, the first possible +W correction would
    // still require W >= 5795 and hence cannot occur.
    assert(-2398.25+741-18.75*116+150>=-3683);
    assert(-2394.03+741-18.75*112+150<=-3603);
    Region r{{-5845,-5794},{-3683,-3603},{-1779,-1749}};
    printf("Upper at the tip, walls");
    wallSet(r,[](auto t){assert(t->id==768||t->id==770||t->id==758);});
    assert(contact(r,&ts[768],50)==always);
    lists(r,[](auto& ws){assert(find(ws.begin(),ws.end(),&ts[768])!=ws.end());});
    assert(ts[768].x==0&&ts[768].z==-1&&ts[768].y==0&&ts[768].o==-1778);
    for(int id:{758,770})assert(ts[id].x==-1&&ts[id].z==0&&ts[id].y==0&&ts[id].o==-5845);
    assert(-1828+.5< -1824);
}
}
int main(){init();portal::check();}
