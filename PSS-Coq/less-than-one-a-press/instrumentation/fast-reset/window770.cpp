// Static first-person ground checks around row 48. See window770.md.
#include "pair1198.h"

const M anchor{-5895.f,-4423.3720703125f,2342.174560546875f,-371.39373779296875f,-5720,1410};
constexpr int turns[]={770,779,770,1130,1139,997,1198,1191};
constexpr int timing[]={1,6,11,16,23,35,45,53};
struct Test{
 bool at770=false,at1191=false,at1508=false,hit=false;
 int endyaw=0;M contact{}, launch{};
};

// Keep all eight turn times relative to 3618. A delay of d means the
// supplied state is d movements earlier. Only the last yaw can then vary.
Test test(M m,int delay=0,bool show=false,bool varied=false){
 Test t;
 int i=0;
 for(int n=1;n<=55+delay;++n){
  int wall=frame(m);
  if(wall<0)return t;
  if(i<8 && n==timing[i]+delay){
   if(wall!=turns[i])return t;
   ++i;
   if(i==1)t.at770=true,t.contact=m;
   if(i==8)t.at1191=true;
   if(show){printf("turn %d ",wall);m.print();puts("");}
  }else if(wall)return t;
 }
 if(m.f!=1508)return t;
 t.at1508=true;
 for(int a=varied?-7680:-7344;a<=(varied?-7152:-7344);a+=16){
  M b=m;b.a=a;
  if(frame(b)!=1189)continue;
  for(int k=1;k<=5;++k) {
   Pair p; int w=frame(b,p);
   if(p.pair && w==-1 && b.s>0 && b.x>=919){
    t.hit=true;t.endyaw=a;t.launch=b;
    if(show){printf("end %d ",a);b.print();puts("");}
   }
   if(w<0)break;
  }
 }
 return t;
}

M start(float x,float z,int a,float s){
 M m=anchor;
 m.x=x;m.z=z;m.a=a;m.s=s;
 m.f=floorAt(x,-4100,z,m.y);assert(m.f);
 return m;
}

// Compare floor, position and signed speed. The -5719 branch can retain
// a distinct facing until the second supplied turn.
bool exact(M a,M b){
 return a.x==b.x && a.z==b.z && a.y==b.y && a.s==b.s && a.f==b.f;
}

void preimages(){
 Test ref=test(anchor);
 for(int d=0;d<=4;++d){
  // Orient before the fixed 3619 turn. Search Z at a convenient X.
  float z=anchor.z+315*d+0.44f*d*d;
  float x=max(-6819,-5980-194*d);
  for(int k=0;k<5;++k){
   M b=start(x,z,-5720,anchor.s-d);
   for(int j=0;j<=d;++j)frame(b);
   z+=ref.contact.z-b.z;
  }
  printf("offset %d x %.9f z %.9f\n",d,x,z);
  for(int a:{-5720,-5719}){
   int same=0,full=0;float low=0,high=0;
   for(int k=-6819*32;k<=-5895*32;++k){
    auto t=test(start(k/32.f,z,a,anchor.s-d),d);
    if(t.hit && exact(t.launch,ref.launch)){
      if(!same)low=k/32.f;
      high=k/32.f;
      ++same;
      if(exact(t.contact,ref.contact))++full;
    }
   }
   printf("  %d : same launch %d same contact %d full range %.9f to %.9f (size %.0f)\n",a,same,full,low,high,(high-low)*32+1);
  }
  auto mid=start(x,z,-5720,anchor.s-d);
  printf("mid");mid.print();puts("");
  for(int j=0;j<=d;++j){int w=frame(mid);printf(" w %d",w);mid.print();puts("");}
 }
}

void fromWest(){
 Test ref=test(anchor);
 // Turn on the opposite side just before the new 3614 start.
 float z=3928;
 for(int i=0;i<5;++i){
    M trial=start(-6720,z,-27048,376.39373779296875f);
    int w=frame(trial);
    assert(w==779);
    z+=3608.7763671875f-trial.z;
 }
 for(int a:{-27048,-27049}){
   int pass=0;float low=0,high=0;
   for(int k=-6819*32;k<=-5895*32;++k){
     M m=start(k/32.f,z,a,376.39373779296875f);
     if(frame(m)!=779)continue;
     auto t=test(m,4);
     if(!t.hit || !exact(t.launch,ref.launch) || !exact(t.contact,ref.contact))continue;
     if(!pass)low=k/32.f;
     high=k/32.f;
     ++pass;
   }
   printf("before 779 yaw %d z %.9f pass %d range %.9f %.9f size %.0f\n",a,z,pass,low,high,(high-low)*32+1);
 }
}

void side(){
 // Whole-unit grid at the side entry, using alternative speeds.
 for(float speed:{-360.7838439941406f,-361.88385009765625f,-365.3937378f,-369.3937378f,-371.3937378f,-374.3937378f,-375.3937378f,-375.9588623f,-376.783966f}){
   int total=0, turn=0, late=0, success=0;
   float best=1e6;
   Test chosen;M begin;
   set<int> headings;
   for(int i=3251;i<=4067;++i){
    for(int a=-5968;a<=-5408;a+=4){
     M m=start(-6690,i,a,speed);
     if(m.f!=778 && m.f!=782)continue;
     ++total;
     auto t=test(m,4,false,true);
     turn+=t.at1191;late+=t.at1508;
     if(t.hit) {
       ++success;
       headings.insert(a);
       float score=hypot(i-3837.f,(a+5720.f)*2.f);
       if(score<best){chosen=t;best=score;begin=m;}
     }
    }
   }
   printf("speed %.9f total %d turn %d late %d success %d yaws %zu",speed,total,turn,late,success,headings.size());
   if(success) {
    printf(" lo %d hi %d best",*headings.begin(),*headings.rbegin());
    begin.print();printf(" turn");chosen.contact.print();printf(" yaw %d",chosen.endyaw);chosen.launch.print();
   }
   puts("");
   fflush(stdout);
 }
}

int main(){
 init();
 preimages();
 fromWest();
 side();
 auto ref=test(anchor,0,true,true);
 assert(ref.hit);
 // Change one coordinate at a time. Grids 4 and 5 also vary the late yaw.
 for(int type=0;type<=5;++type){
  int hits=0,count=0,equal=0,first=0,through=0;
  double lo=0,hi=0;
  bool last=false;
  auto report=[&](){if(last)printf("  range %.9f .. %.9f\n",lo,hi);};
  for(int i=-32768;i<=32767;i++){
   M m=anchor;
   switch(type){
    case 0:m.a=i;break;
    case 1:m.x+=i/32.f;if(m.x> -5895 || m.x< -6819)continue;break;
    case 2:m.z+=i/64.f;break;
    case 3:m.s+=i/4096.f;break;
    case 4:m.a=i;break;
    case 5:m.s+=i/4096.f;break;
   }
   m=start(m.x,m.z,m.a,m.s);
   double v=type==0||type==4?m.a:type==1?m.x:type==2?m.z:m.s;
   auto t=test(m,0,false,type>=4);
   ++count;first+=t.at770;through+=t.at1191;
   if(t.hit) {
    if(!last)lo=v;
    hi=v;
    ++hits;
    if(exact(t.launch,ref.launch))++equal;
   }else if(last)report();
   last=t.hit;
  }
  report();
  printf("grid %d : %d first %d through %d hits %d exact %d\n",type,count,first,through,hits,equal);
 }
}
