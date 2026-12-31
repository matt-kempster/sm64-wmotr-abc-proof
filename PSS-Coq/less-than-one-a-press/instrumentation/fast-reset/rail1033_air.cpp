// Invert flights ending at the second T11 reset. See docs/join1033.md.
// Keep the old crossing as a positive control, never as a controller start.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Enable assertions and binary32 math
#endif
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
namespace join1033 {
using namespace twin;
const twin::Test goal={{{691.1456298828125f,691.2503662109375f},-2347.314453125f,{-5777.91162109375f,-5777.8544921875f}},301.09320068359375f,-13863,-13863};
// Reverse an uninterrupted airborne butt slide between the last lift
// and 1033. Test either no correction or one nonempty wall query.
// The pre-lift ground quarter may use either body correction and any
// direction. Keep extra states if the mesh or rounding test is unsure.
twin::Test wide=goal;
// Backwards, a quarter adds (-2*vx+vz)/4 to P. Minimize with a
// COMMON yaw for both components. Treating the extrema independently
// would let a very long flight head both north and south on one step.
double quarterBound(int r){
 double bound=1e6;
 I speed=wide.speed+I(-.16f,2.86f)*float(r);
 for(int a=(wide.a0-513*r)&~15;a<=wide.a1+513*r;a+=16){
    I x=speed*sn(a),z=speed*cs(a);
    bound=min(bound,(-2.*x.h+z.l)*.25-.01); // .002/component plus slack
 }
 return bound;
}

// Raw input to the lower wall check one or three quarters before touchdown.
// Enclose every ordinary vertical velocity at that point. Keep X and
// Z independent even if the inverse wall query correlated them.
Step raw[]={none,none,none,none};
int back=0;
double lower(int n,int q){
 double p=back?axis(raw[back]):axis(wide.goal);
 for(int r=0;r<n;r++){
    int steps=r?4:q;
    int prefix=r?q+4*(r-1):0;
    steps=max(0,steps-max(0,back-prefix));
    p+=steps*quarterBound(r);
 }
 return p;
}

Step before(int n,int q,I lift,I depth,int limit=35) {
 Step p=wide.goal;p.y=p.y-depth;
 for(int r=0;r<min(n,limit);r++){
    auto dir=step(r,wide.speed,wide.a0,wide.a1);
    I dy=lift-I(n-1-r);
    dy.l=max(dy.l,-18.75f);dy.h=max(dy.h,-18.75f);
    for(int j=0;j<(r?4:q);j++){
       if(back&&(r?q+4*(r-1)+j:j)==back){
          const auto &singlePush=raw[back];
          p.x=singlePush.x;p.z=singlePush.z;
          p.y=clip(p.y,singlePush.y);
          if(!valid(p))return none;
       }
       p.x=p.x-dir.x;p.z=p.z-dir.z;p.y=p.y-dy+I(-.002f,.002f);
       crop(p);
       if(!valid(p))return none;
       if(j+1==(r?4:q)){
          if(n-r>30&&!alt::nearby(p))return none;
          if(r+1==n||r+1==limit)return p;
       }
       if(!freeAir(p))return none;
    }
 }
 abort();
}

// Test where the final nonempty query can end. Include body polls
// even between quarters and give each earlier update all 513 yaw
// units of steering. Ignore compulsory landings for this screen.
void last(int q,bool descending){
 Step p=wide.goal;p.y=p.y-I(0,79.02f);
 int count=0;
 for(int k=0;k<=12;k++){
   for(int up:{30,60,150})for(int r:{24,50}){
     if(r==24&&up!=30)continue;
     Inverse inv;inv.run(p,up,r,k==12?3.f:.5f,0,0);
     for(auto &[pair,b]:inv.contacts){
       ++count;
       assert(up==30&&r==50&&pair.first==1034);
       assert((k==1&&!pair.second)||
              (!descending&&k==3&&q<=2&&pair.second==1038));
       unite(raw[k],b);
     }
   }
   if(k==0){
      // No last contact lands in this box, so the final low
      // query must admit passage with no push.
      assert(count==0);
      Step low=p;low.y.h=wide.goal.y.l-30.5f;
      assert(!identity(low,30,50));p.y.l=low.y.h;
   }
   Vec d=step(k<q?0:1+(k-q)/4,wide.speed,wide.a0,wide.a1);
   p.x=p.x-d.x;p.z=p.z-d.z;p.y=p.y+I(descending?-.001f:-9.38f,18.76f);
 }
 assert(count==1+int(!descending&&q<=2));
}

void test(){
 setup();alt::indexBlocks();launch1585::build();
 wide.speed={301.07996f,301.11005f};wide.a0=-13872;wide.a1=-13857;
 for(bool d:{true,false}){
    puts(d?"Descending, back through 12 quarters":"Any vertical direction, back through 12 quarters");
    for(int q=1;q<=4;q++)last(q,d);
 }
 printf("1034 raw");raw[1].show();printf(" paired raw");raw[3].show();puts("");fflush(stdout);
 // The no-correction case must not contain the known wall-mediated flight.
 Step depart={919.082275390625f,-2369.000244140625f,-5597.662109375f};
 auto depth=goal.goal.y.l-depart.y.l+1;
 assert(contains(run(goal,1,2,1,depth,2),depart));
 assert(!subset(depart,before(2,1,0,depth)));
 // As in twin1510.cpp, any last wall query in the height band ends
 // with P=2X-Z <=10550. The final ground quarter can add at most 390.
 // TwinApproach.prior bounds live support in the same band at P<=9984.
 for(float r:{50.f,24.f}) twin::Barrier{r,10550}.check();
 // k is the number of uncorrected quarters following the sole
 // nonempty wall query. k=0 denotes no query with a hit.
 for(int k:{0,1,3}){
   back=k;
   int cuts=0,small=0,drops=0,bounces=0;
   for(int n=1;n<=35;n++){
     twin::Summary a,b;
     for(int q=1;q<=4;q++){
       for(I h:{I(0,15),I(15,32),I(32,67),I(67,79.02f)}){
         for(int i=-1;i<10;i++){
           auto& c=i<0?a:b;
           if((back==3&&q>2)||q+4*(n-1)<=back)continue;
           c.cells++;
           Step p=before(n,q,i<0?I(0):I(i,min(9.375f,i+1.f)),h);
           if(!valid(p))continue;
           V starts;
           if(i>=0) starts={p};
           else if(!canDrop(p)) continue;
           else {
              if(axis(p)>10950.||lower(n,q)>10950.){
                 assert(p.y.l>=-3900&&p.y.h+150<=700);
                 ++cuts;continue;
              }
              ++small;
              starts=origin(p,wide.speed.h+2.86f*n);
           }
           for(auto u:starts)for(auto &t:tiles){
             if(i>=0&&ts[t.id].y<.9848077f)continue;
             Step s=cut(t.b,u);if(valid(s))c.save(s,t.id);
           }
         }
       }
     }
     if(a.open||b.open){printf("n=%d ",n);a.print("launch");b.print("rebound");}
     assert(!a.open&&!b.open);
     drops+=a.cells;bounces+=b.cells;
   }
   printf("%s 1..35: %d drop and %d bounce intervals, %d cut by P and %d inverse ground checks.\n",
     back==3?"Paired 1034/1038":back?"1034 only":"No pushes",drops,bounces,cuts,small);
   assert(drops==(back==3?272:560-4*back)&&bounces==10*drops);
   // From update 31 even a +37.5 bounce is at terminal downward
   // velocity. At 36+ check the last six movements and their timer polls.
   for(int q=1;q<=4;q++)assert(!valid(before(36,q,0,{0,79.02f},6)));
 }
 puts("Neither an uncorrected flight nor either isolated late probe survives. Wall-assisted reference retained.");
}
}
int main(){join1033::test();}
