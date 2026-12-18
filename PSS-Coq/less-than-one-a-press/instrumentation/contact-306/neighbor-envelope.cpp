// Static, outward rectangle checks for direct quarter launches next to T11.
// Uses the local JP surface dump. See neighbor.md for hypotheses and limitations.
#include "../late-1042/search/air.h"

struct I { float lo,hi; };
I mul(I a,float k){ float u=a.lo*k,v=a.hi*k; return {min(u,v),max(u,v)}; }
I add(I a,I b){return {a.lo+b.lo,a.hi+b.hi};}
I plus_k(I a,float v){return {a.lo+v,a.hi+v};}
bool separate(I a,I b){return a.hi<b.lo||b.hi<a.lo;}
struct Box{ I x,z; };
I plane(const Tri &t,Box p){return plus_k(add(mul(p.x,t.x),mul(p.z,t.z)),t.o);}
struct Rect {int x,z; float h;};
vector<Rect> starts;
const float cut=-5600.42041015625f;
const float cap=307;
const int inner=1038;
void cells(){
 for(int f:{1511,1515}){
  auto&t=ts[f];
  float low=1e8f,hi=-1e8f;
  double minV=1e8,minDrop=1e8;
  int bestX=0,bestZ=0;
  double mY=999, nY=999;
  int n=0;
  for(int i=656;i<=1375;i++)for(int j=-5798;j<=-5272;j++){
   if(!t.contains(i,j))continue;
   float dx=max(0,i-919),dz=max(0.f,cut-j);
   double d=hypot(dx,dz);
   if((d-.002)*4/t.y<minV){minV=(d-.002)*4/t.y;bestX=i;bestZ=j;}
   if(d>cap*t.y/4+.002)continue;
   assert(f==1511 && 880<=i && i<993 && -5675<=j && j< -5614);
   n++;
   Box p{{float(i),i+1.f},{j-1.f,float(j)}};
   const auto&w=ts[inner];
   I r=plane(w,p);
   low=min(low,r.lo);hi=max(hi,r.hi);
   assert(r.lo>-2 && r.hi<32);
   float h=t.floor(i,j);
   // Tighter displacement limit for a launch at or under length 305.9871.
   // For fixed cell height, the largest X raises the bottom of 1038 most.
   double reach=305.9871*t.y/4+.002;
   if(d<=reach){
    double xmax=min(i+1.,919.+sqrt(reach*reach-dz*double(dz)));
    minDrop=min(minDrop,h+60.-(-2459.+90.*(xmax-656)/337.));
   }
   for(float x:{p.x.lo,p.x.hi}){
    assert(w.inside(x,h+60,j));
    mY=min(mY,h+60-(-2459.+90.*(x-656)/337.));
    nY=min(nY,(-2459.+192.*(x-656)/337.)-(h+60));
   }
   starts.push_back({i,j,h});
  }
  printf("%d cells %d smallest necessary length %.6f at (%d,%d)\n",f,n,minV,bestX,bestZ);
  if(n)printf("lower-edge height gap at length <=305.9871 before edge rounding: %.6f\n",minDrop);
  if(n)printf("inner distances %.6f .. %.6f, vertical margins below/above %.6f %.6f\n",low,hi,mY,nY);
 }
}
vector<int> faces;
void walls(){
 for(const Tri&t:ts){
  if(t.id==0||fabsf(t.y)>.01f||t.low> -2100||t.high< -2590)continue;
  int x0=9999,x1=-9999,z0=9999,z1=-9999;
  for(Pt v:t.v){x0=min(x0,v.x);x1=max(x1,v.x);z0=min(z0,v.z);z1=max(z1,v.z);}
  if(x1<380||x0>1650||z1< -6160||z0> -4900)continue;
  assert(t.y==0);faces.push_back(t.id);
 }
}
struct Option {int id; I dx,dz;};
vector<Option> possible(Box b,int radius) {
 vector<Option> ret;
 for(int k:faces){
  auto&t=ts[k];
  I u=t.proj?mul(b.z,-1):b.x;
  if(separate(u,{*min_element(t.u,t.u+3)-.01f,*max_element(t.u,t.u+3)+.01f}))continue;
  auto d=plane(t,b);
  I w={max(0.f,radius-d.hi),min(2.f*radius,radius-d.lo)};
  if(w.lo<=w.hi)ret.push_back({k,mul(w,t.x),mul(w,t.z)});
 }
 return ret;
}
struct Pass{
 int r; bool to_pair; bool to_lower=false;
 long tested=0, branches=0;
 map<vector<int>,long> found;
 void scan(Box b,float h){
  tested++;
  auto list=possible(b,r);
  assert(list.size()<32);
  for(unsigned mask=1; mask<(1u<<list.size()); mask++){
   branches++;
   Box c=b; vector<int> hits;
   for(unsigned j=0;j<list.size();j++)if(mask>>j&1){
    auto &s=list[j]; hits.push_back(s.id);
    c={add(c.x,s.dx), add(c.z,s.dz)};
   }
   if(to_lower){
    if(separate(c.x,{830,993})||separate(c.z,{-5676,-5529}))continue;
    if(separate(plane(ts[inner],c),{-24,24}))continue;
   }else if(to_pair){
    if(separate(c.x,{800,919})||separate(c.z,{cut,-5500}))continue;
    if(separate(plane(ts[903],c),{-50,50})||separate(plane(ts[inner],c),{-50,50}))continue;
   }else{
    if(separate(c.x,{880,993})||separate(c.z,{-5676,-5614}))continue;
    if(separate(plane(ts[inner],c),{-2,32}))continue;
   }
   if(h>.0625f){
    auto x=b.x.lo,z=b.z.lo;
    h/=2;
    for(float i:{x,x+h})for(float j:{z,z+h})scan({{i,i+h},{j,j+h}},h);
    return;
   }
   found[hits]++;
  }
 }
 void run(){
  for(int i=460;i<1580;i+=2)for(int j=-6080;j< -5000;j+=2)
   scan({{float(i),i+2.f},{float(j),j+2.f}},2);
  printf("%s r=%d: rectangles %ld, possible nonempty push lists tested %ld\n",
   to_lower?"initial upper before lower":to_pair?"launch":"arrival",r,tested,branches);
  if(to_pair||r==50)assert(found.empty());
  for(auto &[k,n]:found)for(int t:k)assert(t==1034||t==1038);
  for(auto &[k,n]:found){printf("  possible "); for(int id:k)printf("%d ",id);printf(": %ld\n",n);}
 }
};

// A possible starting lower push would have to pass the upper probe first.
void initial_lower(){
 int n=0;
 double lo=1e9,hi=1e9;
 for(int i=830;i<=993;i++)for(int j=-5676;j<=-5529;j++){
  Box b{{float(i),min(i+1.f,993.f)},{j-1.f,float(j)}};
  if(separate(plane(ts[1038],b),{-24,24}))continue;
  for(int f=1450;f<=1650;f++){
   auto&t=ts[f];
   if(t.y<=.01||!t.contains(i,j))continue;
   float h=t.floor(i,j);
   if(h< -2500||h> -2200)continue;
   n++;
   for(float x:{b.x.lo,b.x.hi}){
    assert(ts[1038].inside(x,h+60,j)||ts[1034].inside(x,h+60,j));
    lo=min(lo,h+60-(-2459.+90.*(x-656)/337.));
    hi=min(hi,(-2357.+90.*(x-656)/337.)-(h+60));
   }
  }
 }
 printf("pre-lower road cells %d, upper projection margins %.6f %.6f\n",n,lo,hi);
}
// Any earlier quarter within the same update shares VX and VZ.
// The possible lower hits add <47 to X and subtract <85 from Z in total.
// The final move needs positive VZ, so the earlier raw Z exceeds its start.
void previous(){
 const auto &a=ts[1038];const auto&b=ts[1034];
 const int xmax=1100,zmax=-5500;
 struct Range{float low=1e9f,high=-1e9f;};
 map<int,int> floors;
 static Range hh[500][500];
 for(int i=700;i<xmax;i++)for(int j=-5800;j<zmax;j++){
  auto &r=hh[i-700][j+5800];
  for(int f=1450;f<=1650;f++){
   auto&t=ts[f];
   if(t.y<=.01||!t.contains(i,j))continue;
   float h=t.floor(i,j);
   if(h<-2500||h>-2200)continue;
   assert(t.y<=1);
   r.low=min(h,r.low);r.high=max(h,r.high);floors[f]++;
  }
 }
 printf("Possible road triangles in previous height table:");
 for(auto [f,n]:floors)printf(" %d",f);
 puts("");
 double minlow=1e9,minhigh=1e9;
 int cross=0,miss=0;
 for(auto p:starts){
  float h0=1e9f,h1=-1e9f;
  assert(p.x-124>=700 && p.x+78<xmax && p.z-78>=-5800 && p.z+86<zmax);
  for(int i=p.x-124;i<=p.x+78;i++)for(int j=p.z-78;j<=p.z+86;j++){
   auto &r=hh[i-700][j+5800];h0=min(h0,r.low);h1=max(h1,r.high);
  }
  assert(h1>=h0);
  bool middle=false;
  for(float x:{float(p.x),p.x+1.f}){
   minlow=min(minlow,h0+60-(-2459.+90.*(x-656)/337.));
   minhigh=min(minhigh,(-2357.+90.*(x-656)/337.)-(h1+60));
   for(float y:{h0+60,h1+60}){
    if(!a.inside(x,y,p.z))middle=true;
    if(!a.inside(x,y,p.z)&&!b.inside(x,y,p.z))miss++;
   }
  }
  if(middle)cross++;
 }
 assert(!miss && minlow>18 && minhigh>18);
 printf("previous upper margins lower %.6f upper %.6f, cells needing shared diagonal reasoning %d, corner misses %d\n",
  minlow,minhigh,cross,miss);
}

void diagonal(){
 // Outer edges are monotone over each checked cell. For the interior diagonal,
 // evaluate the closest floats on each side at every binary32 X.
 const auto &a=ts[1038];const auto&b=ts[1034];
 int n=0, doubleHits=0;
 for(int i=830*16384;i<=993*16384;i++){
  float x=i/16384.f;
  double y=-2459.+192.*(x-656.)/337.;
  float m=float(y), below=m>y?nextafterf(m,-INFINITY):m, above=m<y?nextafterf(m,INFINITY):m;
  auto accepts=[](const Tri&t,int k,float x,float y){
   return (t.h[k]-y)*t.du[k]-(t.u[k]-x)*t.dh[k]>=0;
  };
  assert(accepts(a,0,x,below)&&accepts(b,2,x,above));
  n++;
  if(accepts(a,0,x,above)||accepts(b,2,x,below))doubleHits++;
 }
 printf("diagonal checks %d, at least one double acceptance %d\n",n,doubleHits);
}
struct Trace {
 int last=0,pair=0,j=0,n=0;
 void touch(int q,float r,int t,float x,float z,float y){
  if(q==1&&r==50&&last==903&&(t==1034||t==1038))pair=t;
  if(!q)n++;
  last=t;
 }
 void step(int q,float,float,float,int,float,float){j=q;last=0;}
};
void low(){
 // This last part is a sample grid. The two-update air estimate is heuristic.
 int successes=0; map<int,long> landings;
 float delta=1e8f,small=1e8f;
 for(auto p:starts) for(int k=0;k<16;k++){
  float x=p.x+k/16.f,z=float(p.z),h=p.h,y=h;
  if(x<=919)continue;
  // First downwards binary32 which misses the lower edge of 1038.
  y=float(-2459.+90.*(x-656.)/337.-60.);
  while(ts[1038].inside(x,y+60,z))y=nextafterf(y,-INFINITY);
  while(!ts[1038].inside(x,nextafterf(y,INFINITY)+60,z))y=nextafterf(y,INFINITY);
  int yaw=angle(cut-z,919-x);
  for(int a=16*int(floor(yaw/16.))-16;a<=min(-16,yaw+640);a+=16){
   float v=4*(919.f-x)/(sn(a)*ts[1511].y)+.0004f;
   if(v>=305.98699951171875f||v<0||!isfinite(v))continue;
   M m{x,y,z,v+1,a,1511};
   float ht=0;
   if(floorAt(x,y,z,ht)!=1511)continue;
   Trace t;
   if(frame(m,t)!=-1||t.n||t.j!=1||!t.pair||m.x<919)continue;
   successes++;
   for(int k=0;k<16;k++){
    M air_start=m;
    int t=air(air_start,4096*k,0);
    landings[t>0?air_start.f:t]++;
   }
   if(h-y<delta||v<small){
    string tag=h-y<delta?"height":"speed";
    delta=min(delta,h-y);small=min(small,v);
    printf("%s %g speed %.9g yaw %d start %.9g %.9g %.9g h %.9g post %.9g %.9g %d\n",
     tag.c_str(),h-y,v,a,x,y,z,h,m.x,m.z,t.pair);
   }
  }
 }
 printf("off-height pairs %d\n",successes); for(auto [f,n]:landings)printf("air %d -> %ld\n",f,n);
}
int main(){
 init(); cells(); walls(); previous(); initial_lower();
 Pass{24,true}.run();
 Pass{50,false}.run();
 Pass{24,false}.run(); Pass{50,false,true}.run(); diagonal();low();
}
