// First-bounce survey only. Ideal relative steering must be checked with raw controls.
// See ../../docs/rory-pin.md (from the parent fast-reset directory).
#include "../../late-1042/search/motion.h"
// Track net downhill wall displacement after each pair of tests.
// Callers choose when a new leg begins.
struct ZCorrections {
 double net=0, peak=0;
 void add(float before,float after){
  net+=double(after)-before;
  peak=max(peak,net);
 }
};
struct Air {
 M m; float vy=0,fh=0; int n=0,b=0,ph=0;
 int update(int rel,ZCorrections *correction=nullptr){
  auto &[x,y,z,v,yaw,f]=m;
  float initial=z;
  wall(x,y+60,z,50,0);
  wall(x,y+30,z,24,0);
  if(correction)correction->add(initial,z);
  f=floorAt(x,y,z,fh);if(!f)return -2;
  if(n>=30&&y-fh>500.f)return -1;
  n++;
  v-=.35f;v+=1.5f*cs(rel);v-=1.f;
  yaw=s16(int(float(yaw)+512.f*sn(rel)));
  float dx=.25f*(v*sn(yaw)),dz=.25f*(v*cs(yaw)),dy=.25f*vy;
  int status=0;
  for(int i=1;i<=4;i++){
   float u=x+dx,h=y+dy,w=z+dz;
   float zBefore=w;
   int a=wall(u,h+150,w,50,i);
   int c=wall(u,h+30,w,50,i);
   if(correction)correction->add(zBefore,w);
   int k=floorAt(u,h,w,fh);
   if(!k)return -2;
   f=k;x=u;z=w;y=h;
   if(h<=fh){
    y=fh;
    if(!b&&vy<0&&ts[k].y>=.9848077f){vy=-vy*.5f;b=n;ph=f;return 1;}
    return -3;
   }
   int t=a?a:c;
   if(t&&abs((int)s16(ts[t].ang-yaw))>0x6000)status=-4;
  }
  vy=max(vy-4.f,-75.f);
  return status;
 }
};
struct Input {int n,x,y; Air a;};
vector<Input> readall(const char *name){
 vector<Input> L; Input p;auto &m=p.a.m;
 ifstream in(name);
 while(in>>p.n>>p.x>>p.y>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>p.a.vy)L.push_back(p);
 return L;
}
#ifndef PSS_RORY_FLIGHT_LIBRARY
int main(){
 init(); auto L=readall("../rory890/arch-launches");
 map<int,pair<int,float>> A,B;assert(L.size()==996);printf("loaded %zu\n",L.size());
 #pragma omp parallel
 {
 map<int,pair<int,float>> a,b;ostringstream out;
 #pragma omp for schedule(dynamic,4)
 for(int i=0;i<(int)L.size();i++){
  auto u=L[i];if(u.a.m.s<150)continue;
  for(int e=0;e<=24064;e+=512){
   Air q=u.a;
   for(int t=0;t<=27;t++){
    if(t&&q.update(e))break;
    if(t!=0&&t!=8&&t!=14&&t!=19&&t!=23&&t!=27)continue;
    for(int l=-4096;l<=20480;l+=1024){
     Air f=q;int h=0;
     if(t==0&&e>0)break;
     while(f.n<55&&!(h=f.update(l)));
     a[h].first++;a[h].second=max(a[h].second,f.m.s);
     if(h==1){
      int o=f.m.f;
      auto &p=b[o];p.first++;
      if(p.second<f.m.s){
       p.second=f.m.s;
       out<<o<<" "<<f.m.s<<" "<<u.n<<" "<<u.x<<" "<<u.y<<" "<<e<<" "<<t<<" "<<l<<" "<<f.n<<" "<<f.m.x<<" "<<f.m.y<<" "<<f.m.z<<" "<<f.m.a<<" "<<f.vy<<"\n";
      }
     }
    }
   }
  }
 }
 #pragma omp critical
 {cout<<out.str();for(auto kv:a){auto &p=A[kv.first];p.first+=kv.second.first;p.second=max(p.second,kv.second.second);}
 for(auto kv:b){auto &p=B[kv.first];p.first+=kv.second.first;p.second=max(p.second,kv.second.second);}}
 }
 for(auto m:{A,B})for(auto kv:m)cerr<<kv.first<<" "<<kv.second.first<<" "<<kv.second.second<<"\n";
}
#endif
