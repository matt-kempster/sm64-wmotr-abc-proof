// Geometry only. The input rows and relative-angle approximation come from
// the archived upper arch survey. See rory-rail.md for omissions and replays.
#define PSS_RORY_FLIGHT_LIBRARY
#include "rory-archive/flight.cpp"

struct Stats {
 long long count=0, air=0, fast=0, sector=0;
 struct Row {int bounces=0, nextVoid=0, inTunnel=0; float speed=0, gap=0, east=-1e5;};
 map<int,Row> byFloor;
};

int main(){
 init();
 auto L=readall("../rory890/arch-launches");
 assert(L.size()==996);
 vector<Stats> results(L.size());
 #pragma omp parallel for schedule(dynamic,4)
 for(int i=0;i<int(L.size());++i){
  auto u=L[i];
  if(u.a.m.s<180)continue;
  auto &r=results[i];
  mt19937 G(i+1);
  for(int j=0;j<7000;++j){
   int t=1+G()%18,v=t+1+G()%(30-t),w=v+1+G()%(36-v);
   int a=G()%30000,b=6000+G()%21500,c=8192+G()%17000,d=8192+G()%16384;
   if(j%3==1)b=c=d=16384;
   if(j%3==2)a=13000+G()%7000;
   Air f=u.a;
   ++r.count;
   int h=0;
   while(f.n<45){
    h=f.update(f.n<t?a:f.n<v?b:f.n<w?c:d);
    if(h)break;
    if(f.n==34){
     Air q=f;
     auto &[x,y,z,s,yaw,k]=q.m;
     wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
     k=floorAt(x,y,z,q.fh);
     if(k&&y-q.fh<=500){
      ++r.air;
      if(s>=190&&s<=280&&y>=-3650&&y<=-3635){
       ++r.fast;
       if(-22000<=yaw&&yaw<=-8192)++r.sector;
      }
     }
    }
   }
   if(h!=1||f.n<31||f.m.x>-5300)continue;
   auto &p=r.byFloor[f.m.f];
   ++p.bounces;
   p.speed=max(p.speed,f.m.s);
   bool inside=false;
   for(int target:{16384,13000,11264,9400}){
    Air q=f;
    for(int j=1;j<=24;++j){
     int rel=q.m.a < -512 ? target : q.m.a < 0 ? 10240 : 0;
     int rc=q.update(rel);
     if(j==1){
      p.east=max(p.east,q.m.x);
      if(target==16384&&q.m.f==1653)++p.nextVoid;
     }
     if(rc)break;
     if(q.m.z>-1778&&q.m.x>=-6869&&q.m.x<=-5845){
      inside=true;
      p.gap=max(p.gap,q.m.y-q.fh);
     }
    }
   }
   if(inside)++p.inTunnel;
  }
 }
 Stats total;
 for(auto &r:results){
  total.count+=r.count;total.air+=r.air;total.fast+=r.fast;total.sector+=r.sector;
  for(auto &[f,v]:r.byFloor){
   auto &p=total.byFloor[f];
   p.bounces+=v.bounces;p.nextVoid+=v.nextVoid;p.inTunnel+=v.inTunnel;
   p.speed=max(p.speed,v.speed);p.gap=max(p.gap,v.gap);p.east=max(p.east,v.east);
  }
 }
 cout<<"profiles air34 fast34 yaw34\n"<<total.count<<" "<<total.air<<" "<<total.fast<<" "<<total.sector<<"\n";
 cout<<"floor bounces maxSpeed voidNext eastmostNextX tunnel maxTunnelGap\n";
 for(auto &[f,v]:total.byFloor)
  cout<<f<<" "<<v.bounces<<" "<<v.speed<<" "<<v.nextVoid<<" "<<v.east<<" "<<v.inTunnel<<" "<<v.gap<<"\n";
}
