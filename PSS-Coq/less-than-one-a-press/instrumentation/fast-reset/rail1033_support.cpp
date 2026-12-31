// Which supported drops can rejoin the second T11 launch without
// starting on 1510? See docs/join1033.md. This is a backwards cover,
// not a simulation of the input that would enable the drop.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Enable assertions and binary32 math
#endif
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
#include "return_bank.h"
namespace join1033 {
using namespace twin;
const twin::Test goal={{{691.1456298828125f,691.2503662109375f},-2347.314453125f,{-5777.91162109375f,-5777.8544921875f}},301.09320068359375f,-13863,-13863};


using Cells=map<int,set<pair<int,int>>>;
// Check all integers in the fractional support box. Do not force a
// particular query order if two floors share a boundary.
void cells(Step u,Cells &pts){
  for(auto &t:tiles){
     auto s=cut(t.b,u);if(!valid(s))continue;
     for(int x=int(s.x.l);x<=int(s.x.h);x++)
     for(int z=int(s.z.l);z<=int(s.z.h);z++){
        if(!ts[t.id].contains(x,z))continue;
        float h=ts[t.id].floor(x,z);
        if(h<s.y.l||h>s.y.h)continue;
        pts[t.id].insert({x,z});
     }
  }
}
void print(Cells &pts){
 if(pts.empty())printf(" none");
 for(auto &[id,s]:pts){
   printf(" %d(%zu)",id,s.size());
   if(s.size()<=6)for(auto x:s)printf("[%d,%d]",x.first,x.second);
 }
 puts("");fflush(stdout);
}
// One steering update before landing, so launch speed is at most
// 301.111 + 2.86. Permit 76.4 displacement on both axes plus any
// body and ground corrections, including remote support.
V ground(Step p,float tol){
 if(!canDrop(p))return {};
 auto v=full(full({p},60,50,tol,0,0),30,24,tol,0,0);
 for(auto &s:v){
   s.x=s.x+I(-76.4f,76.4f);s.z=s.z+I(-76.4f,76.4f);crop(s);
 }
 return full(full(v,30,24,tol,0,0),60,50,tol,0,0);
}
void oneFlight(I y,float tol,Cells* output){
 auto d=step(0,{301.07996f,301.11005f},-13872,-13857);
 V air={{goal.goal.x,y,goal.goal.z}};
 // vy=0 for every quarter, gravity applies at the end of the update.
 for(int q=1;q<=4&&!air.empty();q++){
   air=full(full(air,30,50,tol,0,0),150,50,tol,0,0);
   V prior;
   for(auto &p:air){
     p.x=p.x-d.x;p.z=p.z-d.z;
     auto u=p;
     if(valid(u)&&freeAir(u))insert(prior,u);
   }
   float body=max(tol,1.f);
   auto groundStarts=full(full(air,30,24,body,0,0),60,50,body,0,0);
   for(auto p:groundStarts)for(auto u:ground(p,q<4?1.f:3.f))cells(u,output[q]);
   air=prior;
 }
}


// The second air movement descends by one unit per quarter. Give the
// wall solver every combination of contacts, including pre-air body polls.
void twoFlight(Cells* output){
 auto g=goal;g.speed={301.07996f,301.11005f};g.a0=-13872;g.a1=-13857;
 for(int q=1;q<=4;q++)for(int j=0;j<4;j++){
    for(auto p:run(g,q,2,1,I(8*j,8*j+8),2)){
       for(auto u:origin(p,g.speed.h+2.86f*2))cells(u,output[q]);
    }
 }
}

// From a projected deceleration endpoint mario_set_forward_vel
// supplies the stored vector even after a sign-changing reflection.
// Enclose update_sliding over continuous strength and lateral sine.
// Products keep the source order. Allow any slope contribution up
// to 10.1 per component and any ordinary loss factor in [0.85,1].
I product(I a,I b){return hull(a*b.l,a*b.h);}
I absBox(I a){
 float l=min(abs(a.l),abs(a.h)),h=max(abs(a.l),abs(a.h));
 return {a.l<=0&&a.h>=0?0.f:l,h};
}
I normBox(I x,I z){
 auto a=absBox(x),b=absBox(z);
 return {sqrtf(a.l*a.l+b.l*b.l),sqrtf(a.h*a.h+b.h*b.h)};
}
struct StickCover{
 int positive=0,negative=0;
 long long leaves=0;
 float upper=0,margin=1e6f;
 void cover(float x,float z,float old,bool forward,I mag,I side,int depth=0){
    I a=I(x)+product(mag*z,side)*.05f;
    I b=I(z)-product(product(a,mag),side)*.05f;
    I n=normBox(a,b);assert(n.l>0);
    auto scale=[&](I u){
       I p=u*old;
       I normalized=hull(I(p.l/n.l,p.h/n.l),I(p.l/n.h,p.h/n.h));
       return product(normalized+I(-10.1f,10.1f),I(.85f,1.f));
    };
    I vx=scale(a),vz=scale(b);
    if(forward){
       float ceiling=normBox(vx,vz).h;
       if(ceiling<300.f){upper=max(upper,ceiling);leaves++;return;}
    }else if(vx.l>absBox(vz).h){
       // The vector points east, between +8192 and +24576.
       // Face yaw [-15416,-12310] remains in the backward half
       // after update_sliding_angle even allowing 512 more turn.
       margin=min(margin,vx.l-absBox(vz).h);leaves++;return;
    }
    assert(depth<20);
    if(side.w()>=mag.w()){
       float m=(side.l+side.h)*.5f;
       cover(x,z,old,forward,mag,I(side.l,m),depth+1);
       cover(x,z,old,forward,mag,I(m,side.h),depth+1);
    }else{
       float m=(mag.l+mag.h)*.5f;
       cover(x,z,old,forward,I(mag.l,m),side,depth+1);
       cover(x,z,old,forward,I(m,mag.h),side,depth+1);
    }
 }
 void check(M p){
    assert(p.a>=-15416&&p.a<=-12310&&abs(p.s)>=239&&abs(p.s)<=512);
    if(p.s>0)positive++;else negative++;
    float x=p.s*sn(p.a),z=p.s*cs(p.a);
    cover(x,z,sqrtf(x*x+z*z),p.s>0,{0,1},{-1,1});
 }
 void print()const{
   printf("Turn-compatible matches: %d positive %d negative, %lld stick rectangles, upper %.9f, reverse margin %.9f\n",
     positive,negative,leaves,upper,margin);
 }
} control;

// Deliberately accept the whole truncated cell and any controller action.
// Report sign as well as magnitude. A matching cell is only a lead.
struct Witness{
 string src;int id=0,t=0;M m{};
 void show()const{
    if(src.empty())return;
    printf(" %s row%d t%d",src.c_str(),id,t);m.print(stdout);puts("");
 }
};
struct Results{
 int count=0,neg=0,fast=0,close=0,bestGap=65536,turn=65536;
 int negGap=65536,flipGap=65536;
 float top=-1e6f,aim=-1e6f;
 Witness fastest,nearest,aimed,flip;
 void add(const Record &r,M p,int t,int moves){
   int gap=abs(int(s16(p.a+13863)));
   // Facing may change by 512 on the ground, then 513 on each
   // regular air movement. Give the entire trig bin and some slack.
   int budget=512+513*moves+15;
   count++;neg+=p.s<=-290;
   bestGap=min(bestGap,gap);
   if(p.s<=-290){
      negGap=min(negGap,gap);
      if(32768-gap<flipGap)flipGap=32768-gap,flip={r.src,r.id,t,p};
   }
   if(p.s>top)top=p.s,fastest={r.src,r.id,t,p};
   if(gap<=budget)control.check(p);
   if(gap<=budget&&p.s>aim)aim=p.s,aimed={r.src,r.id,t,p};
   if(p.s>=290){
      fast++;close+=gap<=budget;
      if(gap<turn)turn=gap,nearest={r.src,r.id,t,p};
   }
 }
};
void compare(Cells (&output)[3][5],const char *workspace){
 filesystem::current_path(workspace);
 for(int a:gArctanTable)assert(a>=0&&a<=8192);
 auto records=readStarts();assert(records.size()==402571);
 map<tuple<int,int,int>,Results> summary;
 for(auto &b:records){
    M m=b.m;
    for(int t=b.t+1;t<=3795&&abs(m.s)>=240;t++){
       if(frame(m)<0)break;
       for(int n:{1,2})for(int q=1;q<=4;q++){
          const auto &bank=output[n][q];auto f=bank.find(m.f);
          if(f==bank.end()||!f->second.count({int(m.x),int(m.z)}))continue;
          summary[{n,q,m.f}].add(b,m,t,n);
       }
    }
 }
 control.print();
 for(auto &[key,v]:summary){
    auto [n,q,f]=key;
    printf("n%d q%d floor%d hits%d <=-290 %d >=290 %d minGap %d within %d",
           n,q,f,v.count,v.neg,v.fast,v.bestGap,v.close);
    if(v.fast)printf(" minFastGap %d",v.turn);
    if(v.neg)printf(" negGap %d flipGap %d",v.negGap,v.flipGap);
    puts("");
    printf(" top");v.fastest.show();
    if(v.fast){printf(" fastNearest");v.nearest.show();}
    if(!v.aimed.src.empty()){printf(" aimed");v.aimed.show();}
    if(v.neg){printf(" opposed");v.flip.show();}
 }
}
void test(const char *workspace){
 setup();alt::indexBlocks();launch1585::build();
 Cells reference[5];
 oneFlight({-2370.f,-2368.f},.5f,reference);
 puts("One movement from Y -2370 to -2368");
 for(int i=1;i<=4;i++){printf("q%d",i);print(reference[i]);}
 assert(reference[1].empty()&&reference[2].empty()&&reference[3].empty());
 assert(reference[4].size()==3&&reference[4].at(1511).size()==411);
 Cells out[3][5];
 // If the last quarter were deeper than 30.5 below the rail, its
 // compulsory collision would miss the box. See rail1033_air.cpp.
 for(int j=0;j<8;j++)oneFlight(goal.goal.y-I(4*j,4*j+4),1.f,out[1]);
 twoFlight(out[2]);
 for(int n:{1,2})for(int q=1;q<=4;q++){
   printf("n%d q%d",n,q);print(out[n][q]);
 }
 assert(out[1][1].empty()&&out[1][2].empty());
 assert(out[1][3].size()==1&&out[1][3].at(1511).size()==942);
 assert(out[1][4].size()==3&&out[1][4].at(1510).size()==2524&&
        out[1][4].at(1511).size()==5235&&out[1][4].at(1515).size()==91);
 // The original wall-assisted launch must pass the two-update screen.
 assert(out[2][1].at(1510).count({993,-5614}));
 if(workspace)compare(out,workspace);
}
}
int main(int argc,char**argv){join1033::test(argc==2?argv[1]:nullptr);}
