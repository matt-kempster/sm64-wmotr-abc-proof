// Backward from land1033. See docs/rail-window.md.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Assertions and binary32 math required
#endif
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
namespace last1033 {
using namespace twin;
const twin::Test target={{{691.1456298828125f,691.2503662109375f},-2347.314453125f,{-5777.91162109375f,-5777.8544921875f}},{301.07996f,301.11005f},-13872,-13857};
struct Hit{
 int k,up,r,a,b;
 Step raw;
};
using Bank=vector<Hit>;
// k counts clear quarters AFTER the probe. Air probes are legal at
// any k. A body probe can occur only just before an update starts.
// The inherited last-12 search already covers k=0 through 12.
Bank walls(int q){
 Step p=target.goal;p.y=p.y-I(0,30.51f);
 // Bound the queried heights even for 140 quarters. A rise of
 // at most 9.38 or a descent of at most 18.76 includes rounding.
 assert(p.y.l-140*9.38>=-3900 && p.y.h+140*18.76+150<=700);
 Bank keep;
 for(int k=0;k<=25;k++){
   if(k>=13&&axis(p)<=10550.){
     for(int up:{30,60,150})for(int r:{24,50}){
       if(r==24&&up!=30)continue;
       if((up==60||r==24)&&(k-q)%4!=0)continue;
       Inverse inv;inv.run(p,up,r,3.f,0,0);
       for(auto &[pair,b]:inv.contacts)
         keep.push_back({k,up,r,pair.first,pair.second,b});
     }
   }
   auto d=step(k<q?0:1+(k-q)/4,target.speed,target.a0,target.a1);
   p.x=p.x-d.x;p.z=p.z-d.z;p.y=p.y+I(-9.38f,18.76f);
 }
 return keep;
}
// Lower bound on the increase of 2X-Z per reverse quarter, keeping
// X and Z on one yaw bin. A per-axis box alone loses that correlation.
double P[35];
vector<Vec> motion;
void cache(){
 for(int r=0;r<=34;r++){
    motion.push_back(step(r,target.speed,target.a0,target.a1));
    P[r]=1e6;
    I speed=target.speed+I(-.16f,2.86f)*float(r);
    for(int a=(target.a0-513*r)&~15;a<=target.a1+513*r;a+=16){
       I x=speed*sn(a),z=speed*cs(a);
       P[r]=min(P[r],(-2.*x.h+z.l)*.25-.01);
    }
 }
}
double minP=1e6;
int outside=0;
bool earlier(const Hit &h,Step p,int q,int n,I lift){
 assert(n<=35);
 int total=q+4*(n-1);
 p.y=clip(p.y,h.raw.y);p.x=h.raw.x;p.z=h.raw.z;
 double bound=axis(p);
 for(int k=h.k+1;k<=total;k++){
    int r=k<=q?0:1+(k-1-q)/4;
    bound+=P[r];
    auto d=motion[r];
    I dy=lift-I(n-1-r);
    dy.l=max(-18.75f,dy.l);dy.h=max(-18.75f,dy.h);
    p.x=p.x-d.x;p.z=p.z-d.z;p.y=p.y-dy+I(-.002f,.002f);
    crop(p);if(!valid(p)){outside++;return false;}
 }
 assert(p.y.l>=-3900&&p.y.h+150<=700);
 minP=min(minP,max(bound,axis(p)));
 if(max(bound,axis(p))>10950.)return false;
 return true;
}
// BEFORE reaching the possible hit in reverse, there can be no other
// hit. Check for forced contact and landing on each intervening quarter.
// At a trial hit itself, omit those filters so the probe can move Mario.
struct Path{
 vector<Step> tail=vector<Step>(26,none);
 int last=0;
 bool init(int q,int n,I lift,I depth){
   Step p=target.goal;p.y=p.y-depth;tail[0]=p;
   last=0;
   for(int k=1;k<=min(25,q+4*(n-1));k++){
     int r=k<=q?0:1+(k-1-q)/4;
     auto d=motion[r];
     I dy=lift-I(n-1-r);
     dy.l=max(-18.75f,dy.l);dy.h=max(-18.75f,dy.h);
     p.x=p.x-d.x;p.z=p.z-d.z;p.y=p.y-dy+I(-.002f,.002f);
     crop(p);if(!valid(p))break;
     last=k;tail[k]=p;
     if(k>=25||k>=q+4*(n-1))break;
     if((k-q)%4==0&&n-r>30&&!alt::nearby(p))break;
     if(!identity(p,30,50)||!identity(p,150,50)||!freeAir(p))break;
   }
   // At 36+ the last six updates are terminal even after a rebound.
   // All six must poll for support. There is no longer clear suffix.
   if(n==36)assert(last<=q+20);
   return last>=13;
 }
};
void test(){
 setup();alt::indexBlocks();launch1585::build();cache();
 for(float r:{50.f,24.f})Barrier{r,10550}.check();
 for(int q=1;q<=4;q++){
    outside=0;minP=1e6;
    auto list=walls(q);
    int rows=0,total=0,best=0,live=0,checks=0;
    map<int,set<int>> cases;
    map<int,set<array<int,4>>> hits;
    for(int n=4;n<=36;n++){
     for(int i=-1;i<10;i++)for(int t=0;t<4;t++){
       Path f{};rows++;
       I vy4=i<0?I(0):I(i,min(9.375f,i+1.f));
       if(!f.init(q,n,vy4,I(t*8,min(t*8+8.f,30.51f))))continue;
       best=max(best,f.last);total++;
       for(auto &h:list)if(h.k<=f.last&&h.raw.y.meets(f.tail[h.k].y)){
          if(h.k==q+4*(n-1)&&h.r==50&&h.up!=60)continue;
          assert(h.k<=19 && n<=35);
          checks++; cases[h.k].insert(n);
          hits[h.k].insert({h.up,h.r,h.a,h.b});
          if(earlier(h,f.tail[h.k],q,n,vy4))live++;
       }
     }
    }
    printf("q%d probe_groups %zu vertical_bins %d clear_to_13 %d max_k_tested %d checks %d cropped %d P_cuts %d survivors %d\n",q,list.size(),rows,total,best,checks,outside,checks-outside-live,live);
    if(checks>outside)printf("minimum P lower bound %.4f\n",minP);
    assert(0==live && rows==1452);
    for(auto &[k,ns]:cases){
       printf("  k%d flights:",k);
       for(int n:ns)printf(" %d",n);
       printf("  probes (height/radius/first/last):");
       for(auto [h,r,a,b]:hits[k])printf(" %d/%d/%d/%d",h,r,a,b);
       puts("");
    }
    fflush(stdout);
 }
}
}
int main(){last1033::test();}
