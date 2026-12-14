#include "motion.h"
struct Rand{
 uint64_t s;
 uint32_t next(){s^=s>>12;s^=s<<25;s^=s>>27;return (s*2685821657736338717ULL)>>32;}
 int n(int n){return next()%n;}
 float r(float a,float b){return a+(b-a)*((next()>>8)*0x1p-24f);}
};
struct Hit{
 float sc=1e9;M start={},at={};int t=0,q=0,last=0,w2=0,w3=0;float x=0,z=0,vx=0,vz=0;int blocked=0;
 void pr(FILE *out,const string&name){
  fprintf(out,"%s %.8g",name.c_str(),sc);start.print(out);
  fprintf(out," : %d.%d %d %d %d",t,q,w3,w2,last);at.print(out);
  fprintf(out," : %.9g %.9g %.8g %.8g %d\n",x,z,vx,vz,blocked);
 }
};
struct Best{int n=0;Hit h;};
using Res=map<string,Best>;
struct Seek{
 M start,at;int t,last=0,w2=0,w3=0,seen=0,pr=0,pair=0,low=0;
 float x,z,vx,vz;int q;Res *res;
 void score(string k,float cost){
  auto &b=(*res)[k];b.n++;
  if(cost<b.h.sc)b.h=Hit{cost,start,at,t,q,last,w2,w3,x,z,vx,vz,low};
 }
 void touch(int j,float r,int id,float px,float pz,float py){
  if(!j)return;
  if(id==1034&&seen==j){pair=1;score("pair",-fabsf(at.s));}
  if(id==903)seen=j;else seen=0;
  if(r==24)low=id;
 }
 void step(int j,float px,float py,float pz,int fid,float u,float v){
  q=j;low=0;seen=0;x=px;z=pz;vx=u;vz=v;
  if(px>750&&px<1100&&pz>-5770&&pz<-5450){
   if(u<-180) {
    float cost=hypotf(px-918.85f,pz+5600.f)+hypotf(vx+306,vz-64)*.6f;
    score("near",cost);
    if(cost<300)score(to_string(last),cost);
    if(u<-275){
      score("west",hypotf(px-918.85f,pz+5600.f));
      if(last==1189)score("west89",hypotf(px-918.85f,pz+5600.f));
    }
   }
  }
 }
 void trial(M b,Res& re,int stop=300,int verb=0,int maxframes=95){
  start=b;last=w2=w3=0;pair=0;res=&re;q=0;x=z=vx=vz=0;low=0;
  for(t=1;t<=maxframes&&fabs(b.s)>stop;t++){
    at=b;
    int w=frame(b,*this);
    if(verb){printf("%d %d",t,w);b.print();printf(" : %.5f %.5f\n",vx,vz);}
    if(w<0){
      if(w==-1&&b.x>730&&b.x<1060&&b.z>-5750&&b.z<-5350)score("air",-fabs(b.s));
      if(pair)score("PAIR",-fabs(b.s));
      return;
    }
    if(w){
      w3=w2;w2=last;last=w;
      if(w>=1187&&w<=1193){
       float u=sn(b.a)*b.s,v=cs(b.a)*b.s;
       score("speed"+to_string(w),-fabs(b.s));
       score("ang"+to_string(w),hypotf(u+306,v-65));
       if(w==1189||w==1190){
        score("aim89",hypotf(u+306,v-65)+.2*hypotf(b.x-1892,b.z+5815));
       }
      }
      if(w==1041||w==1042||w==1037||w==1038||w==1044||w==1186){
       float u=sn(b.a)*b.s,v=cs(b.a)*b.s;
       score("speed"+to_string(w),-fabs(b.s));
       if(w==1041||w==1042)score("1041feed",hypotf(u-210,v+236)+.2*hypotf(b.x-1356,b.z+5166));
      }
    }
  }
 }
};
void merge(Res &a,Res &b){for(auto&[k,y]:b){auto &z=a[k];z.n+=y.n;if(y.h.sc<z.h.sc)z.h=y.h;}}
void show(Res&total,FILE*o=stdout){for(auto &[k,b]:total){fprintf(o,"%d ",b.n);b.h.pr(o,k);}fflush(o);}
M bend(Rand&r,int mode){
 M m={};float h=0;
 m.s=-r.r(343,361);
 m.a=r.n(20001)-10000;
 m.x=r.r(-6869,-5896);
 if(mode==1){m.a=0;m.s=-r.r(356,361);m.x=-6791;}
 if(mode==2){m.s=-r.r(352,361);m.a=r.n(5501)-2750;}
 if(mode==3){m.s=-r.r(354,361);m.a=0;m.x=r.n(2)?r.r(-6791,-6690):r.r(-6080,-5895);}
 m.z=-1778+r.r(0,360)*cs(m.a);
 m.f=floorAt(m.x,-3500,m.z,h);m.y=h;
 return m;
}
#ifndef SKIP_MAIN
int main(int argc,char**argv){
 init();int n=atoi(argv[1]),mode=atoi(argv[2]),stop=atoi(argv[3]);
 if(n<0){
  M m;while(cin>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){Seek s;Res re;s.trial(m,re,stop,1);show(re);}return 0;
 }
 double st=omp_get_wtime();Res total;
 #pragma omp parallel num_threads(7)
 {
  Rand r{(uint64_t) 18792766+omp_get_thread_num()+uint64_t(argc>=5?atoi(argv[4]):0)*16};Seek s;Res re;
  #pragma omp for
  for(int i=0;i<n;i++){auto m=bend(r,mode);s.trial(m,re,stop);}
  #pragma omp critical
  merge(total,re);
 }
 fprintf(stderr,"time %g\n",omp_get_wtime()-st);show(total);
}
#endif
