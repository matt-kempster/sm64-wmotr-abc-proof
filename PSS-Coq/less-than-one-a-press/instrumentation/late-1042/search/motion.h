#pragma once
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using s16=int16_t;using f32=float;
#define AVOID_UB 1
#include "trig_tables.inc.c"
inline float sn(int a){return gSineTable[(uint16_t)a>>4];}
inline float cs(int a){return gSineTable[1024+((uint16_t)a>>4)];}
inline int lookup(float y,float x){return x==0?0:gArctanTable[int(y/x*1024.f+.5f)];}
inline s16 angle(float z,float x){
 float w=fabsf(x),h=fabsf(z);int a=h>=w?lookup(w,h):16384-lookup(h,w);
 if(z<0)a=32768-a;
 return x<0?-a:a;
}
struct Pt{int x,y,z;};
struct Tri{
 float x,y,z,o; Pt v[3]; int id,low,high,ang;
 bool proj,pos;
 float u[3],h[3],du[3],dh[3];
 int dx[3],dz[3],k[3];
 bool inside(float xp,float yp,float zp)const{
  float p=proj?-zp:xp;
  for(int j=0;j<3;j++){
   float t=(h[j]-yp)*du[j]-(u[j]-p)*dh[j];
   if(pos?t>0:t<0)return false;
  }
  return true;
 }
 bool contains(int xp,int zp)const{
  for(int j=0;j<3;j++)if(k[j]+dz[j]*xp-dx[j]*zp<0)return false;
  return true;
 }
 float floor(int xp,int zp)const{return -(xp*x+z*zp+o)/y;}
};
static Tri ts[2048];
struct List{vector<Tri*> w,f;};
constexpr int bits=7,dim=16384>>bits;
static List grid[dim*dim];
inline int cell(int x){return (x+8192)>>bits;}
inline int box(int x,int z){return cell(x)+dim*cell(z);}
bool inrange(int x,int z){return x>-8192&&x<8192&&z>-8192&&z<8192;}
void init(){
 ifstream fin("surfaces"); int id,c=0;
 while(fin>>id){
  auto &a=ts[id];a.id=id;fin>>a.x>>a.y>>a.z>>a.o;
  int xmin=9999,zmin=9999,xmax=-9999,zmax=-9999;
  a.low=9999;a.high=-9999;
  a.proj=fabs(a.x)>.707;a.pos=(a.proj?a.x:a.z)>0;
  for(int i=0;i<3;i++){
   auto &v=a.v[i];fin>>v.x>>v.y>>v.z;
   a.low=min(a.low,v.y-5);a.high=max(a.high,v.y+5);
   a.u[i]=a.proj?-v.z:v.x;a.h[i]=v.y;
   xmin=min(xmin,v.x);xmax=max(xmax,v.x);zmin=min(zmin,v.z);zmax=max(zmax,v.z);
  }
  c++;
  if(a.y<-.01)continue;
  for(int i=0;i<3;i++){
   int j=(i+1)%3;
   a.du[i]=a.u[j]-a.u[i];a.dh[i]=a.h[j]-a.h[i];
   a.dx[i]=a.v[j].x-a.v[i].x;a.dz[i]=a.v[j].z-a.v[i].z;
   a.k[i]=a.v[i].z*a.dx[i]-a.v[i].x*a.dz[i];
  }
  a.ang=angle(a.z,a.x);
  int pad=a.y>.01?0:80;
  for(int i=max(0,cell(xmin-pad));i<=min(dim-1,cell(xmax+pad));i++)
   for(int j=max(0,cell(zmin-pad));j<=min(dim-1,cell(zmax+pad));j++){
    int x=(i<<bits)-8192,z=(j<<bits)-8192;
    if(((x+8192)>>10)<((xmin-50+8192)>>10)||((x+8192)>>10)>((xmax+49+8192)>>10))continue;
    if(((z+8192)>>10)<((zmin-50+8192)>>10)||((z+8192)>>10)>((zmax+49+8192)>>10))continue;
    auto &b=grid[i+dim*j];
    if(a.y>.01)b.f.push_back(&a);
    else{
     if(a.y==0&&fabsf(a.x*(x+64)+a.z*(z+64)+a.o)>144)continue;
     b.w.push_back(&a);
    }
   }
 }
 assert(c==1126);
 for(auto &b:grid)stable_sort(b.f.begin(),b.f.end(),[](Tri* a,Tri*b){return a->v[0].y>b->v[0].y;});
}
struct M{
 float x,y,z,s; int a,f;
 void print(FILE* o=stdout)const{fprintf(o," %.9g %.9g %.9g %.9g %d %d",x,y,z,s,a,f);}
};
inline int floorAt(float x,float y,float z,float& height){
 int xp=x,yp=y,zp=z;
 if(!inrange(xp,zp))return 0;
 for(auto t:grid[box(xp,zp)].f){
  if(!t->contains(xp,zp))continue;
  float h=t->floor(xp,zp);
  if(yp<h-78.f)continue;
  height=h;return t->id;
 }
 return 0;
}
struct Quiet{
 void touch(int q,float r,int t,float x,float z,float y){}
 void step(int q,float x,float y,float z,int fid,float vx,float vz){}
};
static thread_local Quiet nq;
template<class Obs=Quiet> inline int wall(float &x,float y,float &z,float r,int q,Obs& obs=nq){
 int xp=x,zp=z;if(!inrange(xp,zp))return 0;
 float rx=x,rz=z;int k=0,w=0;
 for(auto t:grid[box(xp,zp)].w){
  if(y<t->low||y>t->high)continue;
  float d=t->x*rx+t->y*y+t->z*rz+t->o;
  if(fabsf(d)>r||!t->inside(rx,y,rz))continue;
  obs.touch(q,r,t->id,rx,rz,y);
  x+=t->x*(r-d);z+=t->z*(r-d);if(++k<=4)w=t->id;
 }
 return w;
}
template<class Obs=Quiet> inline int frame(M &m,Obs& obs=nq){
 // First-person deceleration on the road. Return the turning wall, 0, or -1 for air.
 wall(m.x,m.y+60,m.z,50,0,obs);
 wall(m.x,m.y+30,m.z,24,0,obs);
 float h;int fl=floorAt(m.x,m.y,m.z,h);
 if(!fl)return -2;
 m.s+=m.s<0?1.f:-1.f;
 float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
 int u=0;
 for(int q=1;q<=4;q++){
  float x=m.x+ts[fl].y*(vx*.25f),z=m.z+ts[fl].y*(vz*.25f);
  obs.step(q,x,m.y,z,fl,vx,vz);
  wall(x,m.y+30,z,24,q,obs);u=wall(x,m.y+60,z,50,q,obs);
  fl=floorAt(x,m.y,z,h);
  if(!fl)return -2;
  m.x=x;m.z=z;m.f=fl;
  if(m.y>h+100.f)return -1;
  m.y=h;
 }
 if(u){
  int d=abs(int(s16(ts[u].ang-m.a)));
  if(d<0x2AAA||d>0x5555){
   if(m.f>=1781)return -3;
   m.a=s16(2*ts[u].ang-m.a);m.s=-m.s;return u;
  }
 }
 return 0;
}
struct Verbose {
 void touch(int q,float r,int t,float x,float z,float y){printf(" push %d %g %d %.9g %.9g %.9g\n",q,r,t,x,y,z);}
 void step(int q,float x,float y,float z,int fid,float vx,float vz){printf(" step %d %d %.9g %.9g %.9g (%.5f %.5f)\n",q,fid,x,y,z,vx,vz);}
};
