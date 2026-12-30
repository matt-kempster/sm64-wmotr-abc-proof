// Locally supplied freefall, then two neutral controller updates.
// The first ends in freefall landing and the next begins butt slide.
// Ordinary landing without damage or competing action transitions.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Requires assertions and ordinary binary32."
#endif
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

void checkFall(float x,float y,float z,int yaw,int before,int road,float gap,int leaveQ){
    constexpr float speed=357.35f-.35f-1.f;
    static_assert(speed==356.f);
    float h;
    assert(!wall(x,y+60,z,50,0)&&!wall(x,y+30,z,24,0));
    assert(floorAt(x,y,z,h)==before&&h<y&&y+160<ceiling(x,z,h));
    x+=sn(yaw)*speed*.25f;z+=cs(yaw)*speed*.25f;y-=75.f*.25f;
    Contacts a,poll;
    wall(x,y+150,z,50,1,a);wall(x,y+30,z,50,1,a);
    assert(floorAt(x,y,z,h)==road&&y<=h&&h+160<ceiling(x,z,h));
    printf("snap %.9g %.9g %.9g on %d walls %s\n",x,h,z,road,a.list(true).c_str());
    y=h;
    wall(x,y+60,z,50,0,poll);wall(x,y+30,z,24,0,poll);
    assert(floorAt(x,y,z,h)==road&&y-h==gap&&y+160<ceiling(x,z,h));
    Tri &t=ts[road];
    assert(t.y>=.2923717f&&t.y<.9998477f&&abs(int(s16(t.ang-yaw)))<16384);
    printf("poll %.9g %.9g %.9g h %.9g gap %.9g downhill %d walls %s\n",
        x,y,z,h,y-h,t.ang,poll.list(true).c_str());

    // Neutral analog, positive high speed, pre-cap vector. Use the
    // actual rounded velocity in the angle and speed calculations.
    float vx=sn(yaw)*speed,vz=cs(yaw)*speed,mag=sqrtf(vx*vx+vz*vz);
    float gain=10.f*sqrtf(t.x*t.x+t.z*t.z);
    vx=(vx*mag/mag+gain*sn(t.ang))*.98f;
    vz=(vz*mag/mag+gain*cs(t.ang))*.98f;
    int delta=s16(angle(vz,vx)-yaw);
    assert(abs(delta)<512);
    Motion motion{vx,vz,sqrtf(vx*vx+vz*vz),s16(yaw+delta)};
    assert(motion.s>340.f);
    printf("slide %.9g %.9g mag %.9g yaw %d\n",vx,vz,motion.s,motion.yaw);
    Entry e{};e.input={x,y,z,speed,yaw,road};e.x=x;e.z=z;
    Exit out{};Contacts hits;
    bool left=roll(e,motion,hits,out);
    printf("left %d Q%d walls %s\n",left,out.q,hits.list(true).c_str());
    assert(left==(leaveQ!=0)&&out.q==leaveQ);
    if(left){
        assert(out.end.f==1653);
        out.end.print();
        auto f=follow(out.end);
        assert(f.refreshed==1489&&f.contact==1&&f.first==1);
        assert(f.arrival==(leaveQ==2?1496:1489)&&ts[f.arrival].y<.9848077f);
        printf(" refreshed %d first %d arrival %d contact %d\n",f.refreshed,f.first,f.arrival,f.contact);
    }
}
int main(){
    init();indexCeilings();
    checkFall(-1805.66931f,-3076.25f,-3133.10547f,-17664,1653,1456,17.0158691f,0);
    checkFall(-115.052399f,-2639.25f,-5850.45508f,4608,1489,1489,.718261719f,2);
    checkFall(-107.058823f,-2624.25f,-5819.22510f,4096,1489,1489,.559082031f,3);
}
