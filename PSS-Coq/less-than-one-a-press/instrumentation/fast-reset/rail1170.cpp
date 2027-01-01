// Outer cover of all late renewed bounces in rail1516.cpp.
// rail1516.py checks containment, timing and the floor id against
// the first sweep. All cells of the box are granted to each schedule.
#define RAIL1033_FIRST_LIBRARY
#include "rail1033_first.cpp"
namespace after1170 {
using namespace first1033;
void check(){
    link1033::affineContacts=true;
    initialize();
    const Step box={{-1241,-533},{-2590,-2445},{-6692,-6162}};
    int hits=0;
    for(int f=3;f<=7;f++){
        Cells p;
        store(p,box);
        for(int j=1;j<=7&&!p.empty();j++){
            // At most seven updates after the rebound, with up to
            // 513 units of facing change on each remaining update.
            int k=513*(7-j);
            auto d=twin::step(0,{295,318},-14322-k,-13298+k);
            first1033::Touch land;
            advance(p,{d.x,d.z},.5f*f-(j-1),land,false,-2358);
            Step end=late::none;
            for(auto &[key,u]:p)unite(end,u);
            for(auto &[key,u]:land){
                unite(end,u);
                if(key.first==1033)hits++;
            }
            printf("After 1170 f %d j %d remaining %zu landing %zu",f,j,p.size(),land.size());
            if(valid(end))end.show();
            puts("");
        }
    }
    printf("Rail contacts %d wide fallbacks %lld\n",hits,wide);
    if(hits||wide)throw runtime_error("check late continuation");
}
}
int main(){after1170::check();}
