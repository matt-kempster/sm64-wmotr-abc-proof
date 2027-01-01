// Search the positive ground turns above +2767 on the existing 1033 patch.
// The ranking routines are heuristic. Only full quarter-by-quarter replays
// establish successes. A frozen camera sequence is part of this calculation.
#define T11_BEND_LIBRARY
#include "t11_bend.cpp"
namespace positive {
using namespace bend;
using P=bend::Plan;
P previous(){
  P p=bend::first();p.h={2768};p.i=-256;p.j=64;
  p.d={0,203,648,1253,1333,1960,2579,3299,3368,4325,4365,5448,5830,6618,7448,7900,8826,9338,9737,10012,11079,11079,11751,12087,12404,11799,11797,11801,11802,11082,10489,10408,9877,9334,9336,8821,8344,7447,7447,7031,6614,5830,5835,4553,4919,4436,4661,4715,540,825,875,1111,1110,1209,1340,1511,1832,2438,4199};
  return p;
}
bool launch(float speed,const P&p,M& out){
  M q=center;q.s=speed;q.x+=p.i/16384.f;q.z+=p.j/2048.f;
  return exitAt(q,slide303(q,p.h.g,p.h.mag),out);
}
int centered[65536];
// Match nearest available full stick in the requested 16-direction bin.
void indexPad(){
  for(int i=0;i<65536;i++){
    const int c=s16(i);
    auto it=pad.lower_bound(c);
    if(c-prev(it)->first<=it->first-c)--it;
    centered[i]=int(it->first)-c;
  }
}
int choose(int q,int a,int i){
  const int u=(q&~15)+8;
  return u+centered[uint16_t(u+a-flight::ref[i-1].camera)];
}
constexpr int W=160;
// Keep a high speed prefix for each nearby facing at air movement 22.
// Ignore walls while ranking. Price its X and Z displacements to encourage
// passing the pillar. The complete calculator checks the resulting program.
struct Prefix{
  struct Node{float x=0,s=0;int dir=0,prev=-1;double merit=-1e16;float z=0;};
  int bounds[23]{};
  vector<Node> layers[23];
  M initial{};
  Prefix(M m,P ref):initial(m){
    int a=m.a;bounds[0]=a;
    for(int i=1;i<=22;i++){
      a=int(a+512.f*sn(ref.d[i]));
      bounds[i]=a-W;layers[i].resize(2*W+1);
    }
    layers[0].push_back({m.x,m.s,0,-1,0,m.z});
  }
  void solve(double l,double mu=0){
    for(int i=1;i<=22;i++){
      auto&curr=layers[i];auto&prior=layers[i-1];
      for(auto&c:curr)c.merit=-1e16;
      for(int j=0;j<int(prior.size());j++){
        auto &v=prior[j]; if(v.merit< -1e15)continue;
        int a=bounds[i-1]+j;
        int u0=max(-511,min(511,bounds[i]-a-2));
        int u1=max(-511,min(511,bounds[i]+2*W-a+1));
        int lo=max(-16384,(int(asin(u0/512.)*32768/M_PI)&~15)-32);
        int hi=min(16384,(int(asin(u1/512.)*32768/M_PI)&~15)+32);
        for(int u=lo;u<=hi;u+=16){
          int d=choose(u,a,i);if((d&~15)!=u)continue;
          int t=int(a+512.f*sn(d)),k=t-bounds[i];
          if(k<0||k>2*W)continue;
          float s=v.s-.35f+1.5f*cs(d)-1.f;
          float x=v.x,z=v.z;
          for(int n=0;n<4;n++){x+=.25f*s*sn(t);z+=.25f*s*cs(t);}
          double merit=s*(1+(l*.85+mu*.6)*(22-i))-l*x+mu*z;
          if(merit>curr[k].merit)curr[k]={x,s,d,j,merit,z};
        }
      }
    }
  }
  P path(P p,int j){
    for(int i=22;i;i--){
      auto&t=layers[i][j];assert(t.prev>=0);p.d[i]=t.dir;j=t.prev;
    }return p;
  }
};
// Rank suffixes by projected travel in direction theta. At a fixed heading
// sequence travel is nearly affine in speed. We choose the direction at a
// reference speed, then evaluate the actual trajectory from the ground.
struct Tail{
  int ff=48;
  struct Node{int d=0,next=-1;double a=0,b=-1e10;};
  int bound[59];float s0[59];vector<Node> rows[59];
  Tail(int when=48):ff(when){
    P p=previous();float s=267.5;
    int a=-8194;
    bound[22]=a-W;s0[22]=s;rows[22].resize(2*W+1);
    for(int i=23;i<=58;i++){
      if(i<=47)a=int(a+512.f*sn(p.d[i]));
      bound[i]=a-W;
      s-=.35f;s+=1.5f*cs(p.d[i]);s-=1.f;
      s0[i]=s;rows[i].resize(2*W+1);
    }
  }
  void solve(double theta){
    const double px=sin(theta),pz=cos(theta);
    for(int i=58;i>=23;i--){
      auto&current=rows[i-1];auto&next=rows[i];
      for(int j=0;j<=2*W;j++){
        int a=bound[i-1]+j;
        Node pick{};double best=-1e14;
        auto tryBin=[&](int d){
          int t=i<ff?int(a+512.f*sn(d)):a;
          int k=t-bound[i];
          if(k<0||k>2*W)return;
          auto v=i<58?next[k]:Node{0,0,0,0};
          if(v.next<0)return;
          double w=v.a+sn(t)*px+cs(t)*pz;
          float s=s0[i-1]-.35f+1.5f*cs(d)-1.f;
          double cost=w*s+v.b;
          if(i>=ff)cost+=10*sn(d)*(cs(t)*px-sn(t)*pz);
          if(cost>best){best=cost;pick={d,k,w,cost-w*s0[i-1]};}
        };
        if(i<ff){
           int u0=max(-511,min(511,bound[i]-a-2)),u1=max(-511,min(511,bound[i]+2*W-a+1));
           int lo=max(-16384,(int(asin(u0/512.)*32768/M_PI)&~15)-32);
           int hi=min(16384,(int(asin(u1/512.)*32768/M_PI)&~15)+32);
           for(int u=lo;u<=hi;u+=16){
             int d=choose(u,a,i);if((d&~15)==u)tryBin(d);
           }
        }else{
          double diff=theta-(a&~15)*(M_PI/32768.);
          int ideal=int(atan2(10*sin(diff),1.5*(59-i)*cos(diff))*32768/M_PI)&~15;
          for(int j=-3;j<=3;j++)tryBin(choose(ideal+16*j,a,i));
        }
        current[j]=pick;
      }
    }
  }
  P path(P p,int a){
    int j=a-bound[22];
    for(int i=23;i<=58;i++){
       auto&t=rows[i-1][j];assert(t.next>=0);p.d[i]=t.d;j=t.next;
    }return p;
  }
};
void joined(P p,float speed){
  M m;assert(launch(speed,p,m));
  Prefix dp(m,p);Tail tail;
  int end=-8194-dp.bounds[22];
  double left=.001,right=.09;
  double best=1e12;P chosen=p;int n=0;
  vector<pair<int,P>> bank;
  for(int k=0;k<13;k++){
    double l=(left+right)/2;
    dp.solve(l);auto &layer=dp.layers[22];
    if(layer[end].x> -4895)left=l;else right=l;
    for(int j=0;j<=2*W;j++){
      int a=dp.bounds[22]+j;
      if(abs(a+8194)>W||a> -8192)continue;
      auto&v=layer[j];if(v.prev<0||v.x> -4895||v.x< -4902)continue;
      P q=dp.path(p,j);bank.emplace_back(a,q);
    }
  }
  printf("prefixes %zu\n",bank.size());
  double phi=.1;
  for(int k=0;k<=32;k++){
    double angle=.12+.00125*k;
    tail.solve(angle);
    double current=1e12,x=0,z=0;int heading=0;
    for(auto &[a,pg]:bank){
      auto q=tail.path(pg,a);auto r=play(speed,q,true);n++;
      if(r.e<current){current=r.e;x=r.r.m.x;z=r.r.m.z;heading=a;}
      if(r.e<best){best=r.e;chosen=q;phi=angle;}
    }
    printf("angle %.6f error %.6f x %.4f z %.4f yaw %d\n",angle,current,x,z,heading);fflush(stdout);
  }
  printf("n=%d phi=%.6f\n",n,phi);display(speed,chosen);
  if(play(speed,chosen,true).hit)check(speed,chosen,true);
}

P threshold(){
 P p=previous();
 p.d={0,203,648,968,1620,1960,2629,2964,3612,4043,4714,5448,6216,6612,7450,7893,8341,8820,9833,10488,11079,11079,11803,12700,12630,11800,11798,11802,11128,11081,10410,10488,9832,9334,8825,8826,8344,7897,7447,6613,6617,6218,5445,5451,4759,4711,4379,4373,328,389,459,452,524,611,742,935,1238,1862,3628};
 return p;
}
void skip(float speed,int shift,double mu,int ff){
  P p=previous();M m;assert(launch(speed,p,m));Prefix dp(m,p);Tail tail(ff);
  for(int i=1;i<=22;i++)dp.bounds[i]+=int(shift*pow(i/22.,3));
  for(int i=22;i<=35;i++)tail.bound[i]+=int(shift*pow((36-i)/14.,1.8));
  const int end=W;
  double left=.001,right=.125;
  vector<pair<int,P>> bank;
  for(int k=0;k<11;k++){
    double l=(left+right)/2;
    dp.solve(l,mu);auto &layer=dp.layers[22];
    auto &v=layer[end];int a=dp.bounds[22]+end;
    printf("yaw %d l %.6f mu %.4f x %.3f z3 %.3f speed %.4f\n",a,l,mu,v.x,v.z-.25f*v.s*cs(a),v.s);
    if(v.x> -4895)left=l;else right=l;
    for(int j=0;j<=2*W;j++){
      int a=dp.bounds[22]+j;auto &v=layer[j];
      if(v.prev<0||v.x> -4895||v.x< -4950||v.z-.25f*v.s*cs(a)> -3300.998)continue;
      P q=dp.path(p,j);
      bank.emplace_back(a,q);
    }
  }
  printf("bank %zu\n",bank.size());fflush(stdout);
  if(bank.empty())return;
  double best=1e12;P chosen=p;
  for(int j=0;j<15;j++){
    double phi=.09+j*.004;
    tail.solve(phi);
    for(auto &[a,pg]:bank){
      auto q=tail.path(pg,a);auto r=play(speed,q,true);
      if(r.e<best){best=r.e;chosen=q;}
    }
  }
  display(speed,chosen);
}

P broadPair(){
   P p=threshold();
   int start[]={0,346,643,963,1624,1964,2297,2964,3612,4043,4714,5448,6216,6612,7450,7893,8341,8820,9833,10488,11079,11079,11847,12628};
   copy(begin(start),end(start),p.d.begin());p.h={2816};p.i=256;p.j=-64;
   return p;
}
int aim(int a,int t,int i){
    if(abs(a-t)>512)return 100000;
    int d=int(asin(clamp((t-a-(t<0?.5:-.5))/512.,-1.,1.))*32768/M_PI)&~15;
    int best=100000;
    for(int j=-16;j<=16;j++){
      int r=choose(d+j*16,a,i);
      if(int(a+512.f*sn(r))==t&&abs(r)<abs(best))best=r;
    }
    return best;
}
// Change an intermediate yaw while preserving both adjacent endpoints.
// Try two disjoint changes in the first leg and refine the second leg.
void refine(P p,float s){
  M m;assert(launch(s,p,m));
  int a[48];a[0]=m.a;
  for(int i=1;i<48;i++)a[i]=int(a[i-1]+512.f*sn(choose(p.d[i],a[i-1],i)));
  struct Update{int i,d,e;};
  vector<Update> changes;
  for(int i=1;i<=21;i++)for(int x=a[i]-42;x<=a[i]+42;x++){
    int d=aim(a[i-1],x,i),e=aim(x,a[i+1],i+1);
    if(d==100000||e==100000)continue;
    changes.push_back({i,d,e});
  }
  double score=1e10;P best=p;
  auto test=[&](P&q){
    float x=m.x,v=m.s;int h=m.a;
    for(int i=1;i<=22;i++){
      int d=choose(q.d[i],h,i);
      h=int(h+512.f*sn(d));v-=.35f;v+=1.5f*cs(d);v-=1.f;
      for(int t=1;t<=4;t++)x+=.25f*v*sn(h);
    }
    if(x> -4895||x< -4896.25f)return;
    auto r=play(s,q,true);
    if(r.e<score){score=r.e;best=q;}
  };
  test(p);
  for(auto u:changes){
    P q=p;q.d[u.i]=u.d;q.d[u.i+1]=u.e;test(q);
    for(auto v:changes)if(v.i>=u.i+2){
      P t=q;t.d[v.i]=v.d;t.d[v.i+1]=v.e;test(t);
    }
  }
  for(int round=0;round<2;round++){
    p=best;
    for(int i=23;i<=46;i++)for(int x=a[i]-36;x<=a[i]+36;x++){
      int d=aim(a[i-1],x,i),e=aim(x,a[i+1],i+1);
      if(d==100000||e==100000)continue;
      P q=p;q.d[i]=d;q.d[i+1]=e;test(q);
    }
    for(int i=1;i<48;i++)a[i]=int(a[i-1]+512.f*sn(choose(best.d[i],a[i-1],i)));
  }
  display(s,best);if(play(s,best,true).hit)check(s,best,true);
}
P success(bool whole){
  P p=whole?broadPair():threshold();
  if(whole){p.d[12]=5445;p.d[13]=7446;p.d[20]=10460;p.d[21]=11798;}
  else{p.d[6]=2293;p.d[7]=3303;}
  return p;
}

constexpr float narrowSpeed=269.942230224609375f;
constexpr float wideSpeed=269.96209716796875f;
// The existing takeoff bounds apply at full magnitude across the patch.
// Try every speed from there through each fixed program's chosen endpoint.
// Reject a speed as soon as it misses a required corner.
void verifySpeed(bool wide){
   float s=wide?wideSpeed:narrowSpeed;
   float first=wide?269.65972900390625f:269.882415771484375f;
   P p=success(wide);
   Turns frozen{};
   auto z=freeze(s,p,true,frozen);
   assert(z.h.g==(wide?2821:2776));
   assert(pad.at(frozen[0])==(wide?pair{-121,-49}:pair{-128,-51}));
   auto corner=z;corner.i=-256;corner.j=64;
   M m;assert(launch(first,corner,m));
   printf("first takeoff %.15f trial %.15f margin %.15f\n",first,s,s-first);
   for(bool use:{false,true}){
     for(float v=first;v<s;v=nextafterf(v,INFINITY)){
       auto q=z;
       bool ok=play(v,q,use,nullptr,use?&frozen:nullptr).hit;
       if(wide&&ok)for(int i:{-256,256})for(int j:{-64,64}){
         q.i=i;q.j=j;ok&=play(v,q,use,nullptr,use?&frozen:nullptr).hit;
       }
       assert(!ok);
     }
   }
   for(float v:{nextafterf(s,0),s}){
     Run r;assert(launch(v,z,r.m));
     Meter costs{};
     for(int i=1;i<=22;i++)assert(r.step(i,z.d[i],costs));
     printf("incoming %.15f movement 22",v);r.m.print();
     printf(" correction %.8f\n",costs.total);
   }
   check(s,p,true,wide);
}
// Compare all raw non-neutral ground sticks in the specified turn range,
// with one frozen 58-stick air program and one relative feedback policy.
// The latter asks nearest() to track the same target bins under a new yaw.
void allSticks(float s){
  auto p=success(false);
  Turns frozen{};assert(play(s,p,true,&frozen).hit);
  int samples[2]={},launches[2]={},hits[2]={},compass[2]={};
  set<int> full,part,successful;
  for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
    float x=raw(i),y=raw(j),m=sqrtf(x*x+y*y);
    if(m==0)continue;
    int t=m>=64;
    if(t){x*=64.f/m;y*=64.f/m;}
    int g=s16(angle(-y,x)+landingCamera-stored);
    if(g<2768)continue;
    (t?full:part).insert(g&~15);
    ++samples[t];
    p.h={g,i,j,t?1.f:(m/64.f)*(m/64.f)};
    M out;if(!launch(s,p,out))continue;
    ++launches[t];
    // play(project=true) rounds full-magnitude ground requests. Check
    // that nearest realizes the very same bin as our raw stick.
    if(t){int changed=0;nearest(g,stored,landingCamera,changed);assert(!changed);}
    auto r=play(s,p,true,nullptr,&frozen);
    hits[t]+=r.hit;
    if(r.hit)successful.insert(g&~15);
    compass[t]+=play(s,p,true).hit;
  }
  for(int bin:successful)printf("successful ground bin %d..%d\n",bin,bin+15);
  printf("ground choices at %.15f, turn +2768..+32767\n",s);
  for(int t:{0,1})printf("%s raw %d bins %zu exits %d fixed-stick hits %d relative requests reprojected %d\n",
    t?"full":"partial",samples[t],(t?full:part).size(),launches[t],hits[t],compass[t]);
}
}
int main(int argc,char**argv){
 using namespace positive;
 assert(argc>=2);
 init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
 bend::center=middle::cell(270);indexPad();
 if(argc==2){verifySpeed(false);verifySpeed(true);allSticks(narrowSpeed);return 0;}
 string mode=argv[2];
 if(mode=="refine"&&(argc==4||argc==5))refine(argc>4?broadPair():threshold(),atof(argv[3]));
 else if(mode=="skip"&&(argc==6||argc==7))skip(atof(argv[3]),atoi(argv[4]),atof(argv[5]),argc>6?atoi(argv[6]):48);
 else if(mode=="joined"&&argc==5){
   auto p=previous();p.h={atoi(argv[3])};assert(p.h.g>=2768&&p.h.g<=32767);
   joined(p,atof(argv[4]));
 }else return 2;
}
