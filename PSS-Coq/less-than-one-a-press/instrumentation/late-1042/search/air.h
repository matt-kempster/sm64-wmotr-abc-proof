#define main back_main
#include "back.cpp"
#undef main
struct Hist{
 int seen=0,pair=0,ii=0,blocks=0;float px=0,pz=0;vector<int> touches;
 void step(int q,float x0,float y,float z0,int f,float u,float v){
   ii=q;seen=0;
 }
 void touch(int q,float r,int i,float a,float b,float y){
   if(i==1041)blocks++;
   if(q&&i==1034&&seen==903)pair=1;
   if(i==903){px=a;pz=b;}
   seen=i;touches.push_back(i);
 }
};

int air(M &b,int ang1,int ang2,int repeat=2){
 float vy=0;
 for(int i=0;i<repeat;i++){
  wall(b.x,b.y+60,b.z,50,0,nq);
  wall(b.x,b.y+30,b.z,24,0,nq);
  int a=i?ang2:ang1;
  b.s+=b.s<0?.35f:-.35f;b.s+=cs(a)*1.5f;b.s+=b.s<0?2.f:-1.f;
  float v=sn(a)*10;float u=b.s*sn(b.a)+v*cs(b.a),w=b.s*cs(b.a)-v*sn(b.a);
  for(int j=1;j<=4;j++){
   float x=b.x+u*.25f,z=b.z+w*.25f,y=b.y+vy*.25f,h=-1e6f;
   int up=wall(x,y+150,z,50,j,nq);int lo=wall(x,y+30,z,50,j,nq);
   b.f=floorAt(x,y,z,h);
   b.x=x;b.z=z;b.y=y;
   if(y<=h){b.y=h;return 4*i+j;}
   if(up&&abs(int(s16(ts[up].ang-b.a)))>0x6000)return -2;
  }
  vy-=4;
 }
 return 0;
}
int checkAir(M b){
 if(b.x<=919)return 0;
 for(int i=0;i<16;i++)for(int a:{16384,0,-16384,-32768}){
  M m=b;int t=air(m,16384+i*4096,a);
  if(t>0&&m.f>=1028&&m.f<=1033)return t;
 }return 0;
}
int pairCheck(M& b,Hist& h,int top=7){
 for(int i=0;i<top;i++){
  int k=frame(b,h);if(k<0)return k==-1&&h.pair&&!h.blocks && b.x>919 ?checkAir(b):0;
 }
 return 0;
}
