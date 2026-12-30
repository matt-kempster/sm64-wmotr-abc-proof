// Candidate airborne ledge queries on the two observed climbs.
// Use the existing triangle calculator. The query point is hypothetical.
// We do not supply a Mario state, or infer that an air action is reached.
#include "../late-1042/search/motion.h"

void test(int side,float x,float z,int low,int high) {
    float road;
    int fl=floorAt(x,ts[low].floor(int(x),int(z)),z,road);
    if (fl!=low) return;
    // Use a representative airborne foot height one above the road.
    float y=road+1.f;
    float xx=x,zz=z;
    int upper=wall(xx,y+150,zz,50,1);
    int lower=wall(xx,y+30,zz,50,1);
    if (upper || !lower || (xx-x)*side>0) return;
    float r,h;
    fl=floorAt(xx,y,zz,r);
    if (fl!=low || y<=r) return;
    auto const& w=ts[lower];
    float a=xx-w.x*60.f,b=zz-w.z*60.f;
    int id=floorAt(a,y+160,b,h);
    if (id!=high || h-y<=100) return;
    printf("%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",
       lower,fl,id,x,y,z,xx,zz,r,a,b,h,h-r-100.f);
}

int main(){
    init();
    puts("wall,road,rail,inX,feetY,inZ,pushedX,pushedZ,roadY,ledgeX,ledgeZ,ledgeY,window");
    // Half a unit into the wall from the controller positions.
    test(1,-5872.078125f+.5f,-2607.886474609375f,1409,981);
    test(-1,-6817.46826171875f-.5f,-1833.0595703125f,1408,1133);
    for(int z=-1779;z>=-2800;--z){
        for (auto [id,side,low,high]: {tuple<int,int,int,int>{783,1,1409,981},
              {785,-1,1408,1133},{785,-1,1406,1133},{785,-1,1408,1131},
              {785,-1,1406,1131},{1067,1,1412,983},{1067,1,1412,984}}){
            auto const& w=ts[id];
            // Slightly inside contact. Use int Z plus a fixed fractional part.
            float q=z-.5f, x=(49.5f-w.z*q-w.o)/w.x;
            test(side,x,q,low,high);
        }
    }
}
