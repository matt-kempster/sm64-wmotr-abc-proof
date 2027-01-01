// Correlated launch envelopes for the positive turn branches.
#define T11_GAINS_LIBRARY
#include "t11_gains.cpp"
namespace origins {
using namespace gains;
map<tuple<int,int,int>,Envelope> byColumn;
map<int,Envelope> byYaw;
void add(State p,Position pos,Position u,B v,B yaw,B priorY){
    if(v.h<260.11676)return;
    for(int x=int(pos.x.l);x<=int(pos.x.h);x++)
    for(int z=int(pos.z.l);z<=int(pos.z.h);z++){
        float h,g;
        int id=floorAt(x,priorY.l,z,h);
        assert(id&&id==floorAt(x,priorY.h,z,g));
        if(priorY.l>h+100.f)continue;
        assert(h>=pos.y.l&&h<=pos.y.h);
        byColumn[{id,x,z}].add(u.x,h,u.z,v,yaw);
        for(int ya=int(yaw.l)>>4;ya<=(int(yaw.h)>>4);ya++)
            byYaw[ya].add(u.x,h,u.z,v,yaw);
    }
}
void scan(){
    for(int j=0;j<1024;j++)assert(gArctanTable[j]<=gArctanTable[j+1]);
    widthX=.20f;widthZ=.16f;
    columns=add;
    project({{259.89111328125f,269.94219970703125f},dir(173,1533),{0,1}});
    E.show();
    printf("q3 columns %zu yaw bins %zu\n",byColumn.size(),byYaw.size());
    for(auto& [t,e]:byColumn){
        auto [id,x,z]=t;
        printf("floor %d X %d Z %d ",id,x,z);e.show();
    }
    for(auto& [a,e]:byYaw){printf("yaw %d ",a*16);e.show();}
}
}
#ifndef T11_Q133START_LIBRARY
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    origins::scan();
}
#endif
