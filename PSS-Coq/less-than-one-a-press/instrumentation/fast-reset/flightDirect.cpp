// Direct departures from floor 1597. Check the common freefall suffix
// first, without needing to approximate all earlier horizontal steering.
#define PSS_FLIGHT1591_LIBRARY
#include "flight1591.cpp"
namespace direct1597 {
using flight1591::rewindWall;
using flight1591::possibleHits;
using flight1591::drift;
using flight1591::vmin;
using flight1591::vmax;
using flight1591::finish;
using flight1591::last;
const M inputs[]={
 {5245.66846f,-242.481827f,5238.47168f,330,32000,1597},
 {5245.66846f,-242.481827f,5238.47168f,330,32256,1597},
 {5299.62354f,-239.706772f,5259.45947f,350,-32000,1597},
 {5299.62354f,-239.706772f,5259.45947f,350,-31744,1597},
 {5299.62354f,-239.706772f,5259.45947f,350,-31488,1597},
 {5299.62354f,-239.706772f,5259.45947f,350,-31232,1597}
};
struct Vertical {
    float h[136];
    explicit Vertical(float y){
        h[0]=y;
        for(int i=0;i<135;i++)h[i+1]=h[i]+max(-75,-4*(i/4))*.25f;
    }
};
// Test the actual floor query for every truncated coordinate. Include
// points on both triangles, even for target coordinates outside 1541.
I road(Step p){
    I out(1e6,-1e6);
    for(int i=int(p.x.l);i<=int(p.x.h);i++)
    for(int j=int(p.z.l);j<=int(p.z.h);j++){
        float h;
        int id=floorAt(i,p.y.l,j,h);
        assert(id==1220||id==1541);
        out=hull(out,h);
    }
    return out;
}
Step target(float h){return {{1489,1512},h,{-2788,-2765}};}
void undoAir(Step& p,int rem,float yPrev){
    rewindWall(p,30,50);rewindWall(p,150,50);
    I speed(vmin-.16f*rem,vmax+2.86f*rem);
    I side=rem?I(-10,10):I(9.5f,10);
    p.x=p.x-drift(finish,last,speed,side,true)+I(-.002f,.002f);
    p.z=p.z-drift(finish,last,speed,side,false)+I(-.002f,.002f);
    p.y=yPrev;
}
void undoBody(Step& p){rewindWall(p,30,24);rewindWall(p,60,50);}
float maxGap[4];
// An active freefall at the landing could start only on 31,32 or 33.
// The poll at the switch sees the two body checks already applied.
void run(M m,int index){
    Entry e{};assert(startPoint(1597,m.x,m.z,e));
    assert(e.input.y==m.y);e.input=m;
    Contacts c{};Exit edge;
    assert(roll(e,slide303(m,0,1),c,edge));
    const M a=edge.end;
    printf("line%d input%.0f yaw%d q%d support %d at %d %d ->",index,m.s,m.a,edge.q,
           edge.edge,int(edge.preX),int(edge.preZ));a.print();puts("");
    Vertical v(a.y);
    assert(v.h[131]>-1940&&v.h[132]<-1944&&v.h[133]<-1960);
    printf(" y131 %.8f y132 %.8f y133 %.8f\n",v.h[131],v.h[132],v.h[133]);
    // Even the later quarter that passes the loose height window
    // already encountered the road on update 33. Include the intervening
    // body checks, which the earlier height-only test could not see.
    possibleHits=0;
    Step later=target(v.h[133]);
    undoAir(later,0,v.h[132]);undoBody(later);
    I before=road(later);
    printf(" Q1 prior");later.show();printf(" floor %.5f..%.5f\n",before.l,before.h);
    assert(v.h[132]<before.l);
    Step p=target(v.h[132]);
    auto h=road(p);assert(v.h[132]<h.l);
    for(int k=33;k>=31;k--){
        for(int q=4;q>=1;q--)undoAir(p,33-k,v.h[4*(k-1)+q-1]);
        I floors=road(p);
        float gap=p.y.h-floors.l;
        printf(" before %d",k);p.show();
        printf(" floor %.6f..%.6f maxGap %.6f\n",floors.l,floors.h,gap);
        maxGap[33-k]=max(maxGap[33-k],gap);
        assert(gap<500 && p.y.l>floors.h);
        if(k>31)undoBody(p);
    }
    printf(" possible wall queries %d\n",possibleHits);
    assert(!possibleHits);
}
}
int main(){
    setup();indexCeilings();
    int i=0;
    for(auto m:direct1597::inputs)direct1597::run(m,++i);
    for(int k=31;k<=33;k++)printf("movement %d max gap %.6f\n",k,direct1597::maxGap[33-k]);
}
