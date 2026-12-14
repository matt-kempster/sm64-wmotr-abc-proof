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
bool finish(M b,Hist&h,string label,int start=0,int n=8){
 int list[16];
 for(int j=start;j<n;j++){
  int w=frame(b,h);list[j]=w;
  if(w<0){
   if(w!=-1||!h.pair||h.blocks)return false;
   printf("%s",label.c_str());
   for(int k=start;k<=j;k++)printf(" %d",list[k]);printf(" :");b.print();printf(" %.6f %.6f :",h.px,h.pz);
   for(auto i:h.touches)printf(" %d",i);puts("");return true;
  }
 }
 return false;
}
int main(){
 init();auto w=ts[1037];printf("%d %d %d\n",w.ang,ts[1189].ang,ts[1041].ang);
 M base{1311.19727f,-2285.47729f,-5312.60596f,-335.092377f,-8418,1515};
 int yaw=s16(2*w.ang-base.a);
 float s=-base.s;
 printf("%d %.6f %.6f\n",yaw,s*sn(yaw),s*cs(yaw));
 set<int> found;
 for(float off=-120;off<=195;off+=.5f){
  M p{base.x-off*w.x-.984f*s*sn(yaw),0,base.z-off*w.z-.984f*s*cs(yaw),s+1,yaw,0};
  if(!road(p))continue;
  for(int l=0;l<6;l++){
   M b=p;Hist h;int k=frame(b,h);
   if(k<0)break;
   float ds=(b.x-base.x)*(-w.z)+(b.z-base.z)*w.x;
   if((k==1037||k==1042)&&!found.count(k)&&finish(b,h,to_string(k))){
    printf("before:");p.print();printf(" after:");b.print();puts("");found.insert(k);break;
   }
   p.x+=w.z*ds;p.z-=w.x*ds;if(!road(p))break;
  }
 }
 M from{1328.4798583984375f, -2280.256103515625f, -5292.01171875f, -288.82330322265625f,-8009,1515};
 int hits=0;
 for(int i=305000;i<362000;i+=4)for(int a=-8820;a<=-7350;a+=8){
  M b=from; b.a=a;b.s=-i*.001f;
  M c=b;int k=0;
  for(int j=0;j<3;j++){k=frame(c);if(k&&j!=2)break;}
  if(k!=1189)continue;
  Hist h;if(finish(c,h,"angle",0,4)){
   printf("seed");b.print();printf(" bend");c.print();puts("");if(++hits==20)return 0;
  }
 }
}
