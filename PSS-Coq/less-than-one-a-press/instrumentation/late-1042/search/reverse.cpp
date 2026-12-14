#include "motion.h"
struct Event{
 int h=0,pr=0,ii=0;float px,pz,x,z;
 void step(int q,float x0,float y,float z0,int f,float u,float v){
   ii=q;h=0;pr=0;x=x0;z=z0;
 }
 void touch(int q,float r,int i,float a,float b,float y){
   if(q&&i==1034&&pr==903)h=1;
   if(i==903){px=a;pz=b;}
   pr=i;
 }
};
bool travel(M &b,int n,float &dx,float &dz){
 float xx=b.x, zz=b.z, s=b.s;int fl=b.f;float y=b.y;
 for(int j=0;j<n;j++){
  if(j%4==0)s-=1;
  float u=ts[fl].y*.25f;xx+=(s*sn(b.a))*u;zz+=(s*cs(b.a))*u;
  if(j+1<n){
   float h=0;fl=floorAt(xx,y,zz,h);
   if(!fl||h< -4200){fl=1510;h=-2369;}
   y=h;
  }
 }
 dx=xx;dz=zz;return true;
}
int main(){
 init();
 for(int i: {1187,1189,1191,1037,1038,1041,1044,1186})fprintf(stderr,"%d %d \n",i,ts[i].ang);
 for(int wid:{1189,1187,1191})for(int n=8;n<=17;n++)for(int yaw=-16704;yaw<=-9830;yaw+=16){
  auto &w=ts[wid];float vx=sn(yaw),vz=cs(yaw);
  for(int xx=0;xx<18;xx++)for(int zz=0;zz<10;zz++){
   float x=918.999f-xx*.25f,z=(-50.0f-ts[903].o-ts[903].x*x)/ts[903].z+.01f+zz*.30f;
   float d=(x*w.x+z*w.z+w.o-50)/(vx*w.x+vz*w.z);
   M b{x-d*vx,-2240,z-d*vz,d*4/n/.984f+n*.125f,yaw,0};
   float h;
   if(b.s<280||b.s>367||b.x<1300||b.x>2290||b.z<-6670||b.z>-4700)continue;
   if(b.z<min({w.v[0].z,w.v[1].z,w.v[2].z})-60||b.z>max({w.v[0].z,w.v[1].z,w.v[2].z})+60)continue;
   b.f=floorAt(b.x,b.y,b.z,h);if(h<-3000||b.f<1400)continue;b.y=h;
   float a,c;
   for(int it=0;it<5;it++){travel(b,n,a,c);b.s+=((x-a)*vx+(z-c)*vz)*4/n/.984f;}
   M p=b;Event e;int rem=0;M prev;
   for(int k=0;k<(n+3)/4;k++){
    prev=p;rem=frame(p,e);
    if(rem)break;
   }
   if(rem!=-1||!e.h||e.ii!=(n-1)%4+1)continue;
   printf("%d %d %d %d %d %d %.8f",wid,n,yaw,xx,zz,s16(2*w.ang-yaw),p.s);b.print();prev.print();printf(" %.6f %.6f %.6f %.6f\n",e.px,e.pz,p.x,p.z);
  }
 }
}
