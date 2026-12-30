// Compare local contact thresholds on two PSS tables, one process each.
// The supplied starts and isolated floor queries do not imply reachability.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use assertions and ordinary binary32."
#endif
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

namespace castQueries {
void departure(bool alt,bool from1088){
    float x=from1088?-3930.f:2000.f,y=from1088?3113.f:-1740.f,z=from1088?1672.f:-2400.f;
    const int f=from1088?1571:1541;
    const int yaw=from1088?16384:-32768;
    const float speed=from1088?356.f:365.f;
    float h;
    if(from1088)assert(floorAt(x,y,z,h)==1088&&h==y);
    Contacts hits;
    wall(x,y+60,z,50,0,hits);wall(x,y+30,z,24,0,hits);
    assert(hits.list(true)==(from1088?"0/50/822;0/50/866":""));
    assert(floorAt(x,y,z,h)==f&&y>h+100.f&&ceiling(x,z,h)>y+160.f);
    const auto& t=ts[f];
    assert(t.y>=.2923717f&&t.y<.9998477f&&abs(int(s16(yaw-t.ang)))<16384);
    printf("%s,poll,%d,%.9g,%.9g,%.9g,%.9g,%.9g,1,%.9g\n",
           alt?"chop":"near",f,x,y,z,h,y-h,speed);
    auto motion=forward(t,speed,yaw);
    motion.vx*=.98f;motion.vz*=.98f;
    float s=sqrtf(motion.vx*motion.vx+motion.vz*motion.vz);
    assert(abs(int(s16(angle(motion.vz,motion.vx)-yaw)))<0x4000);
    assert(s==(from1088?350.429016f:358.672974f));
    x+=t.y*(motion.vx*.25f);z+=t.y*(motion.vz*.25f);
    assert(!wall(x,y+30,z,24,1)&&!wall(x,y+60,z,50,1));
    assert(floorAt(x,y,z,h)==f&&y>h+100.f&&ceiling(x,z,h)>y+160.f);
    if(!from1088)assert(x==2000.f&&z==(alt?-2489.22509765625f:-2489.225341796875f));
    printf("%s,q1,%d,%.9g,%.9g,%.9g,%.9g,%.9g,1,%.9g\n",
           alt?"chop":"near",f,x,y,z,h,y-h,s);
}
void compare(bool alt){
    init();indexCeilings();
    departure(alt,true);departure(alt,false);

    // Synthetic ground quarter endpoint exactly on the higher cutoff.
    float x=1494.f,y=-1842.5054931640625f,z=-2785.f,h;
    assert(!wall(x,y+30,z,24,1)&&!wall(x,y+60,z,50,1));
    int f=floorAt(x,y,z,h);
    bool left=y>h+100.f;
    printf("%s,synthetic_drop,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%d,\n",
           alt?"chop":"near",f,x,y,z,h,y-h,left);
    assert(f==1541&&left!=alt&&ceiling(x,z,h)>y+160.f);
    assert(h==(alt?-1942.5054931640625f:-1942.505615234375f));

    // Opposite direction on the same triangle. An exact 100-unit
    // gap in the baseline becomes strictly larger than 100.
    x=2000.f;y=-1841.80712890625f;z=-2778.f;
    assert(!wall(x,y+30,z,24,1)&&!wall(x,y+60,z,50,1));
    f=floorAt(x,y,z,h);
    left=y>h+100.f;
    printf("%s,synthetic_leave,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%d,\n",
           alt?"chop":"near",f,x,y,z,h,y-h,left);
    assert(f==1541&&left==alt&&ceiling(x,z,h)>y+160.f);
    assert(h==(alt?-1941.8072509765625f:-1941.80712890625f));

    // Isolated integer query. This is floor selection only, before
    // interpreting the result as any particular action or snap.
    f=floorAt(220,-2483,-6820,h);
    assert(f==(alt?1493:1491)&&h==-2405.f);
    assert(ts[1493].floor(220,-6820)==(alt?-2405.f:-2404.999755859375f));
    printf("%s,synthetic_floor,%d,220,-2483,-6820,%.9g,%.9g,,\n",
           alt?"chop":"near",f,h,-2483.f-h);
}
}
int main(int argc,char**argv){
    assert(argc==2);
    string mode=argv[1];assert(mode=="near"||mode=="chop");
    if(mode=="near")puts("mode,test,floor,x,y,z,h,gap,over100,speed");
    castQueries::compare(mode=="chop");
}
