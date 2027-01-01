// Terminal wall contacts before the q85 or q86 cut. See t11-clock-last.md.
// Reuses the pre-cut wall set and yaw/position bounds of t11_east.cpp.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace lastpush{
using namespace pillar;
constexpr double north=-3300.998;
long long calls=0;
void split(B x,B z,int r,int flats) {
    calls++;
    auto& t=ts[1390];
    if(flats&&x.l>-4588) return;
    if(flats&&z.l>-3251+r)return;
    B d=x*t.x+z*t.z+t.o;
    if(d.l>r||d.h< -r)return;
    B push=B(float(r))-B(max(-float(r),d.l),min(float(r),d.h));
    B flat=(z+float(3251+r))*float(flats);
    if(double(push.l)+flat.l>116.01)return;
    B u=x+push*t.x, v=z+push*t.z;
    for(int k=0;k<flats;k++)v=v-(z+float(3251+r));
    // If this were on m, the next normal movement is too short.
    bool now=266*(u.l+4588.)-154*(v.h+3251.)<7100;
    // If one or more quarters remain, the next-to-last position
    // must be far enough east to absorb their westward travel.
    bool prev=u.h>-4588+33&&v.l<north&&v.h>-3261.11-58;
    bool older=u.h>-4588+63&&v.l<north;
    if(!now&&!prev&&!older)return;
    B* s=x.h-x.l>z.h-z.l?&x:&z;
    assert(s->l<s->h);
    float h=s->h,m=min(nextafterf(h,-INFINITY),.5f*(h+s->l));
    s->h=m;split(x,z,r,flats);s->h=h;s->l=nextafterf(m,INFINITY);split(x,z,r,flats);
}
void run(){
    // The inclusive triangle tests can only return 1390 at or beyond
    // Z=-3251. For 1374/1388, X cannot be east of the vertical edge.
    for(int t:{1374,1388,1390}){
        auto& a=ts[t];
        printf("wall %d projection %d normal %.9f %.9f %.9f\n",t,a.proj,a.x,a.y,a.z);
        for(auto p:a.v)if(t==1390)assert(p.z>=-3251);else assert(p.x<=-4588);
    }
    assert(ts[1390].proj&&ts[1390].y==0);
    for(int id:{1374,1388})assert(!ts[id].proj&&ts[id].x==0&&ts[id].y==0&&ts[id].z==-1&&ts[id].o==-3251);
    for(int t:{1374,1388,1390}){
        auto &a=ts[t];
        for(B y: {B(-10039.f,nextafterf(-10034.f,-INFINITY)),B(-10034.f,-3057.f),B(nextafterf(-3057.f,INFINITY),-3052.f)}){
            if(t==1390){
                for(B z:{B(-8192.f,nextafterf(-3251.f,-INFINITY)),B(nextafterf(-2985.f,INFINITY),8192.f)})
                    assert(contact({{-8192,8192},y,z},&a,50)==never);
            }else assert(contact({{nextafterf(-4588.f,INFINITY),8192},y,{-8192,8192}},&a,50)==never);
        }
    }
    assert(75*70+118<hypot(427.59+4374,5704.06-3251));
    assert(-7728-3*512>-16384);
    assert(7100-70*hypot(266.,154.)-5>-15300);
    double west=1e9,both=1e9,south=0;
    for(int a=-7680;a<=-6209;a++){
        double v=4*49.99/cs(a);
        double x=-sn(a)*v*.25;
        west=min(west,x);south=max(south,270.20*cs(a)*.25);
        for(int b=a-512;b<=a+512;b++)
            both=min(both,x-.25*sn(b)*(v-.16));
    }
    printf("west %.9f both %.9f south %.9f\n",west,both,south);
    assert(west>33.01&&both>63.01&&south<57.99);
    // Raw column for 1390. The x bound follows from the wall distance.
    auto &a=ts[1390];
    assert(a.x*(-4648.f)+a.z*(-3251.f)+a.o< -50);
    assert(a.x*(-4374.f)+a.z*(-2985.f)+a.o> 50);
    for(int r:{24,50})for(int f=0;f<=2;f++)split({-4648,-4374},{-3251,-2985},r,f);
    printf("closed %lld boxes\n",calls);
}
}
int main(){init();lastpush::run();}
