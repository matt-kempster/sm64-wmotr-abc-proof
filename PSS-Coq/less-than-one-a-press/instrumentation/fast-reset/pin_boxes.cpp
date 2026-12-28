// At the first forward speed >=280 during an ordinary positive strip brake,
// try an independent Cartesian product of every proposed Q1 point and speed.
// Uses only the existing local static braking calculator, no controller model.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
using Key=pair<float,float>;
constexpr int yaw=-24544;
constexpr float low=280, high=280+4134/32768.f;
struct Rect{float x1,x2,z1,z2;};
float previous(float a){return nextafterf(a,-INFINITY);}
float nextv(float a){return nextafterf(a,INFINITY);}
float shift(float s,float d){return ts[1541].y*(s*d*.25f);}
static Rect query(Rect pos) {
 return {previous(pos.x1+shift(high,sn(yaw))), nextv(pos.x2+shift(low,sn(yaw))),
         previous(pos.z1+shift(high,cs(yaw))), nextv(pos.z2+shift(low,cs(yaw)))};
}
void project(Rect rect,float oldY,set<Key>& out){
 auto b=query(rect);uint64_t states=0,paired=0;float lx=5000,hx=0,lz=5000,hz=-5000;
 for(float ux=b.x1;ux<=b.x2;ux=nextv(ux))for(float uz=b.z1;uz<=b.z2;uz=nextv(uz)){
  ++states;float x=ux,z=uz,h=0;Pin p;
  int k=wall(x,oldY+30,z,24,1,p);
  int u=wall(x,oldY+60,z,50,1,p);
  if(k!=0||u!=1050||p.pairs!=1||p.radius!=50)continue;
  ++paired;
  int fl=floorAt(x,oldY,z,h);
  float check;
  assert(deck(fl)&&oldY<=h+100&&floorAt(x,-1940,z,check)==fl&&h==check);
  out.insert({x,z});lx=min(lx,x);hx=max(hx,x);lz=min(lz,z);hz=max(hz,z);
 }
 printf("Q1 Y %.12f X %.12f..%.12f Z %.12f..%.12f. %lu/%lu paired, %zu unique after pushes, X %.8f..%.8f Z %.8f..%.8f\n",oldY,b.x1,b.x2,b.z1,b.z2,paired,states,out.size(),lx,hx,lz,hz);
 assert(paired==states);
}
int main(){
 init();assert(ts[1541].y==ts[1220].y && ts[1541].z==ts[1220].z);
 set<Key>out;
 project({1456,1456.6f,-2810,-2809.3f},ts[1220].floor(1456,-2809),out);
 project({1456,1456.6f,-2810,-2809.3f},ts[1220].floor(1456,-2810),out);
 project({1479.6f,1480.05f,-2786.7f,-2785.95f},ts[1541].floor(1479,-2786),out);
 project({1479.6f,1480.05f,-2786.7f,-2785.95f},ts[1541].floor(1479,-2785),out);
 uint64_t seen=0,unique=0,failed=0,won=0,late=0;float top=0;
 for(int i=0;i<4135;i++){
  set<Key>after;float v=low+i/32768.f;
  for(auto [x0,z0]:out){
   float x=x0,z=z0,h=0;int fl=floorAt(x,-1940,z,h);
   assert(deck(fl));bool live=true;++seen;
   for(int q=2;q<=4;q++){
    x+=shift(v,sn(yaw));z+=shift(v,cs(yaw));
    Pin p;
    wall(x,h+30,z,24,q,p);int u=wall(x,h+60,z,50,q,p);
    assert((q==3&&u==1050&&p.pairs==1)||(q!=3&&!u&&!p.last));
    float hh;int f=floorAt(x,h,z,hh);
    if(!deck(f)||h>hh+100){live=false;break;} h=hh;
   }
   if(live){float check;assert(deck(floorAt(x,-1940,z,check))&&check==h);after.insert({x,z});}
   else ++failed;
  }
  unique+=after.size();
  for(auto [x,z]:after){
   M m{x,0,z,v,yaw,0};m.f=floorAt(x,-1940,z,m.y);assert(deck(m.f));
   int r=trial(m,315.1f);
   if(r>=0)++won;
   if(m.s>=282)++late;
   top=max(m.s,top);
  }
 }
 printf("Q2-Q4 completions %lu failures %lu unique ends %lu reached 282 %lu won %lu highest loss %.12f\n",seen,failed,unique,late,won,top);
 assert(!won && !failed && unique==10993 && top==282.640289306640625f);
}
