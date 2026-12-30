// Three local PSS slide-entry checks. The action and incoming motion are
// supplied. None of the three establishes a route from the normal warp.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use checked assertions and ordinary binary32 operations."
#endif
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

namespace remote19 {
struct Query {float x,y,z,h; int f;};
enum Pass {poll,air,ground};
Query query(Pass pass,float x,float y,float z,int expected,const string &walls){
    Contacts hits;
    if(pass==air){
        wall(x,y+150,z,50,1,hits);
        wall(x,y+30,z,50,1,hits);
    }else if(pass==ground){
        wall(x,y+30,z,24,1,hits);
        wall(x,y+60,z,50,1,hits);
    }else{
        wall(x,y+60,z,50,0,hits);
        wall(x,y+30,z,24,0,hits);
    }
    float h;
    int f=floorAt(x,y,z,h);
    assert(f);
    float roof=ceiling(x,z,h);
    string log=hits.list(true);
    printf("%s %s xyz %.9g %.9g %.9g floor %d height %.9g gap %.9g roof %.9g angle %d\n",
           pass==poll?"poll":pass==air?"air":"ground",log.empty()?"-":log.c_str(),
           x,y,z,f,h,y-h,roof,ts[f].ang);
    assert(log==walls&&f==expected&&roof>max(h,y)+160.f);
    return {x,y,z,h,f};
}

// PSS very slippery class. An aligned stored vector with zero analog
// uses loss .98 and full forward along stored slide yaw uses .98+.02.
// Either way the lateral term vanishes. Compute the uncapped velocity.
void quarter(Query p,float speed,int yaw,bool full,int target,bool leaves){
    Tri &t=ts[p.f];
    assert(t.y>=.2923717f && t.y<.9998477f);
    auto v=forward(t,speed,yaw);
    assert(.98f+.02f==1.f);
    if(!full){v.vx*=.98f;v.vz*=.98f;}
    float mag=sqrtf(v.vx*v.vx+v.vz*v.vz);
    assert(abs(int(s16(angle(v.vz,v.vx)-yaw)))<0x4000 && mag>300.f);
    printf("slide vector %.9g %.9g speed %.9g\n",v.vx,v.vz,mag);
    auto g=query(ground,p.x+t.y*(v.vx*.25f),p.y,p.z+t.y*(v.vz*.25f),target,"");
    assert((g.y>g.h+100.f)==leaves);
    if(p.x==2000.f)assert(g.x==2000.f&&g.z==-2489.225341796875f);
}

void check(){
    init();indexCeilings();
    // 1. Supplied position already on 1088. No incoming quarter assumed.
    float h;
    assert(floorAt(-3930,3113,1672,h)==1088 && h==3113);
    auto high=query(poll,-3930,3113,1672,1571,"0/50/822;0/50/866");
    assert(high.y>high.h+100 && ts[high.f].y<.9998477f);
    assert(ts[high.f].ang==15097);
    quarter(high,356.f,16384,false,1571,true);

    // 2. A supplied airborne butt slide, age 20, zero bounces spent.
    // The neutral air update steers by zero. Floor 1493 is too steep
    // for the first-bounce branch even with actionState == 0.
    auto p=query(poll,135.36441f,-2418.25f,-6847.52832f,1653,"");
    constexpr int yaw=13104;
    float speed=357.35f-.35f-1.f;
    assert(speed==356.f);
    auto a=query(air,p.x+.25f*(speed*sn(yaw)),p.y-75.f*.25f,p.z+.25f*(speed*cs(yaw)),1493,"");
    assert(a.x==220&&a.z==-6820&&a.y<=a.h && ts[a.f].y<.9848077f);
    auto b=query(poll,a.x,a.h,a.z,1490,"0/50/1184;0/50/1194");
    assert(19<b.y-b.h&&b.y-b.h<20);
    quarter(b,speed,yaw,true,1493,false);

    // 3. Supplied freefall landing action. The location is remote already.
    auto c=query(poll,2000,-1740,-2400,1541,"");
    assert(c.y>c.h+100.f && ts[c.f].ang==-32768);
    quarter(c,365.f,-32768,false,1541,true);
}
}
int main(){remote19::check();}
