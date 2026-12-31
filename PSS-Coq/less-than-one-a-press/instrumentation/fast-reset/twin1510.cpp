// Inverse static search before the first of nim's two T11 relaunches.
// Compile with assertions and -ffp-contract=off. See docs/twin1510.md.
// An interval may admit extra cases. Never treat a surviving box as a
// controller input, and never treat a failed positive control as a route
// exclusion. No initial state or replay is needed to run this calculator.
#define AIMLAUNCH_LIBRARY
#include "aimlaunch.cpp"
namespace twin {
using namespace launch1585;
struct Side {I x=0,z=0;int u=0,w=0,count=0;};

// Within one wall query all distances use the same uncorrected point.
// For vertical normals, maximize the sum of the two distances over
// the rectangle. Permit .02 total rounding slack for both distances
// (each has two products and two nontrivial additions in this box).
bool separated(const Tri& t,const Tri& u,I x,I z,float r){
 if(t.y!=0||u.y!=0)return false;
 double a=double(t.x)+u.x,b=double(t.z)+u.z;
 double top=a*(a>0?x.h:x.l)+b*(b>0?z.h:z.l)+double(t.o)+u.o;
 return top< -2*r-.02;
}
// Enumerate the optional and compulsory pushes of one query in order.
// Return -1 to request subdivision if the 128-entry buffer is too small.
// Keep the first wall and last wall. For >4 contacts we grant any
// returned wall to avoid pruning on the wrong one.
int hits(Step a,float r,const vector<Tri*>& list,Step want, Side* out,bool& clear){
 auto [x,y,z]=a;
 int n=1;out[0]={x,z};
 for(auto t:list){
     if(y.l>t->high||y.h<t->low)continue;
     I d=x*t->x+y*t->y+z*t->z+t->o;
     if(d.l>r||d.h< -r)continue;
     bool sure=d.l>=-r&&d.h<=r&&y.h<=t->high&&y.l>=t->low;
     I p=t->proj?z*(-1):x;
     bool skip=false;
     for(int j=0;j<3;j++){
         I side=(t->h[j]-y)*t->du[j]-(t->u[j]-p)*t->dh[j];
         if(!t->pos)side=side*(-1);
         if(side.l>0){skip=true;break;}
         if(side.h>0)sure=false;
     }
     if(skip)continue;
     I push=r-I(max(-r,d.l),min(r,d.h));
     if(sure)clear=false;
     int k=n;if(!sure&&n>64)return -1;
     for(int i=0;i<k;i++){
         auto s=out[i];
         if(!sure)out[n++]=s;
         if(s.u&&separated(*t,ts[s.u],x,z,r)){out[i].count=-1;continue;}
         out[i]={s.x+push*t->x,s.z+push*t->z,s.u?s.u:t->id,s.u?t->id:0,s.count+1};
     }
     int m=0; for(int i=0;i<n;i++)if(out[i].count>=0)out[m++]=out[i]; n=m;
 }
 int m=0;
 for(int i=0;i<n;i++)if(out[i].u&&out[i].x.meets(want.x)&&out[i].z.meets(want.z))out[m++]=out[i];
 return m;
}

// Reverse r ordinary air turns from the touchdown velocity. A turn
// can gain at most .16, lose at most 2.86 and turn at most 513.
// Include the full bin below the lower yaw endpoint and .002 per
// component for the reverse position subtraction and float slack.
Vec step(int r, I v,int a0,int a1){
 I x=late::empty,z=x;
 for(int a=(a0-513*r)&~15;a<=a1+513*r;a+=16){
   I s=v+I(-.16f,2.86f)*float(r);
   x=hull(x,s*sn(a));z=hull(z,s*cs(a));
 }
 return {x*.25f+I(-.002f,.002f),z*.25f+I(-.002f,.002f)};
}


// Invert a single probe. Subdivision sharpens the result, but a leaf
// always keeps the whole input region for a surviving contact list.
struct Inverse {
   map<pair<int,int>,Step> contacts;
   int up=0,r=50;
   float tol=0;
   bool force=false;
   int lo,hi,through=0;
   void search(Step a,const vector<Tri*>& walls,Step want){
      Side sides[128];
      bool clear=true;
      int n=hits({a.x,a.y+up,a.z},r,walls,want,sides,clear);
      if(!n)return;
      bool can=n<0;int kept=0;
      for(int i=0;i<n;i++){
          auto &s=sides[i];
          if(force&&s.count<=4&&bonk(s.w?s.w:s.u))continue;
          if(through){
             auto &f=ts[through];
             I d=s.x*f.x+(a.y+30)*f.y+s.z*f.z+f.o;
             if(d.l>50||d.h< -50)continue;
          }
          can=true;sides[kept++]=s;
      }
      if(!can)return;
      if(n>=0)n=kept;
      Step b=a; I *p=&a.x,*q=&b.x;
      if(a.z.w()>p->w()){p=&a.z;q=&b.z;}
      if(a.y.w()>p->w()*3&&tol<4){p=&a.y;q=&b.y;}
      float m=(p->l+p->h)*.5f;
      if(n>=0&&(m<=p->l||m>=p->h||p->w()<tol)){
          assert(n>0);
          for(int i=0;i<n;i++){
             auto t=contacts.emplace(make_pair(sides[i].u,sides[i].w),none);
             unite(t.first->second,a);
          }
          return;
      }
      assert(m>p->l&&m<p->h);
      p->h=m;q->l=m;
      search(a,walls,want);search(b,walls,want);
   }
   bool bonk(int id)const{
       return aimturn::distance(ts[id].ang,(lo+hi)/2)>24576+(hi-lo+1)/2;
   }
   void run(Step want,int u,int rad,float t,int x,int y,bool require=false){
      I h=want.y+u;
      up=u;r=rad;lo=x;hi=y;force=require;tol=t;
      for(auto &a:alt::candidates){
         if(h.l>a.y1||h.h<a.y0)continue;
         auto &b=a.wall;
         if(want.x.l>b.x.h+a.margin||want.x.h<b.x.l-a.margin||
              want.z.l>b.z.h+a.margin||want.z.h<b.z.l-a.margin)continue;
         search({b.x,want.y,b.z},*b.walls,want);
      }
   }
};

// Remove earlier compulsory landings, respecting int truncation
// and lookup order. Grant the skip from below as well as a flight
// above a surface. Large boxes may be kept without narrowing.
bool freeAir(Step &p){
 // If y is above the highest possible selected floor or below a
 // surface the floor routine can skip, allow continuation. No ceilings.
 crop(p);
 if(!valid(p))return false;
 if(p.x.w()*p.z.w()>50000)return true;
 Step out=none;
 for(int x=int(p.x.l);x<=int(p.x.h);x++)
 for(int z=int(p.z.l);z<=int(p.z.h);z++){
   I h=p.y;
   // exclude only ranges where one floor is certain to cause landing,
   // or an earlier match will necessarily cause one too.
   if(h.l>h.h)continue;
   for(auto t:grid[box(x,z)].f)if(t->contains(x,z)){
      float level=t->floor(x,z);
      if(float(int(h.h))<level-78.f)continue;
      if(float(int(h.l))<level-78.f){
           if(h.h<=level)h.h=min(h.h,level-76.99f);
           break;
      }
      h.l=max(h.l,level);
      break;
   }
   if(h.l<=h.h)unite(out,{clip(p.x,span(x)),h,clip(p.z,span(z))});
 }
 p=out;return valid(p);
}
double axis(Step p){return 2.*p.x.l-p.z.h;}

using V=vector<Step>;
bool subset(Step a,Step b){
 return a.x.l>=b.x.l&&a.x.h<=b.x.h&&a.z.l>=b.z.l&&a.z.h<=b.z.h&&a.y.l>=b.y.l&&a.y.h<=b.y.h;
}
void insert(V&v,Step p){
 crop(p);if(!valid(p))return;
 for(auto &b:v)if(subset(p,b))return;
 v.erase(remove_if(v.begin(),v.end(),[&](Step b){return subset(b,p);}),v.end());
 v.push_back(p);
}
Step hull(V&v){Step r=none;for(auto p:v)unite(r,p);return r;}
bool identity(Step p,int up,int r){
 crop(p);if(!valid(p))return false;
 if(p.x.w()>100||p.z.w()>100)return true;
 Side out[128];
 for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
 for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
    bool ok=true;
    hits({p.x,p.y+up,p.z},r,grid[i+dim*j].w,p,out,ok);
    if(ok)return true;
 }
 return false;
}
V full(V nodes,int up,int r,float tol,int a,int b,bool force=false){
 V out;
 for(Step want:nodes){
   Inverse B;
   B.run(want,up,r,tol,a,b,force);
   if(identity(want,up,r))insert(out,want);
   for(auto &q:B.contacts)insert(out,q.second);
 }
 return out;
}
V air(V v,int k,int r,int a,int b){
 // Impact in an earlier air update cannot be erased by landing in the last one.
 // If a lower hit would be head-on, grant any non-bonking upper contact.
 float tol=k<4?.8f:4.f;
 if(r>0){
    V safe=full(full(v,30,50,tol,a,b,true),150,50,tol,a,b,true);
    for(auto p:v){
        Inverse low;low.run(p,30,50,tol,a,b,false);
        for(auto &[walls,raw]:low.contacts){
          Inverse high; high.through=walls.first;
          high.run(raw,150,50,tol,a,b,true);
          for(auto &e:high.contacts)insert(safe,e.second);
        }
    }
    return safe;
 }
 return full(full(v,30,50,tol,a,b),150,50,tol,a,b);
}
struct Test{
  Step goal;
  I speed;
  int a0,a1;
};
const Test goals[]={{{993.00012207f,-2369.0002441f,-5614.000488f},307.640472f,-14216,-14216},
      {{{993,995},{-2369.5,-2368.5},{-5616,-5614}},{304,320},-15100,-12600}};

// Last movement q has 1..4 quarters. Earlier movements are complete.
// fall is the (uncapped) downward distance per quarter on the last
// movement. Gravity adds one per movement, and the cap is 18.75.
// Start with Mario's Y before snapping up onto the target surface.
V run(Test goal,int q,int n,I fall,I depth,int end){
  int k=0;
  auto p=goal.goal;p.y=p.y-depth;
  V v={p};
  for(int r=0;r<n;r++){
     auto dir=step(r,goal.speed,goal.a0,goal.a1);
     int a0=goal.a0-r*513,a1=goal.a1+r*513;
     I dy=I(r)-fall;
     dy.l=max(dy.l,-18.75f);dy.h=max(dy.h,-18.75f);
     for(int i=0;i<(r?4:q);i++){
       v=air(v,k,r,a0,a1);
       V tmp;
       for(auto u:v){
         u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
         crop(u);if(!valid(u))continue;
         if(i+1<(r?4:q)){if(!freeAir(u))continue;}
         else if(n-r>30&&!alt::nearby(u))continue;
         insert(tmp,u);
       }
       k++;
       v=tmp;
       // Reverse the pre-movement body probes only at a frame edge.
       if(i+1==(r?4:q)){
         v=full(full(v,30,24,k<4?.8:4,a0,a1),60,50,k<4?.8:4,a0,a1);
         if(r+1<n){
             tmp.clear();for(auto u:v)if(freeAir(u))insert(tmp,u);
             v=tmp;
         }
       }
       if(v.empty())return {};
       // A merge only enlarges the current cover.
       if(v.size()>24)v={hull(v)};
     }
     if(r+1==end)break;
  }
  return v;
}

// Require a drop on the final ground quarter. The first floor that
// could be accepted must be far below or the test cannot succeed.
bool canDrop(Step p) {
    if(!valid(p))return false;
    if(p.x.w()*p.z.w()>500000)return true;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        bool stop=false;
        for(auto f:grid[box(x,z)].f){
            if(!f->contains(x,z))continue;
            float h=f->floor(x,z);
            if(int(p.y.h)<h-78.f)continue;
            if(int(p.y.l)>=h-78.f&&p.y.h<=h+100.f)stop=true;
            break;
        }
        if(!stop)return true;
    }
    return false;
}

// Include a pre-slide body correction. Permit any shift to a new
// floor, including remote sliding, if a same-height support existed
// before the body's two wall queries.
V origin(Step p,float speed){
  if(!canDrop(p))return {};
  auto v=full(full({p},60,50,2,0,0),30,24,2,0,0);
  float b=(speed+1)*.25f+.05f;
  for(auto &s:v){
    s.x=s.x+I(-b,b);s.z=s.z+I(-b,b);crop(s);
  }
  return full(full(v,30,24,2,0,0),60,50,2,0,0);
}

// Bound each nonempty probe independently. With too many optional
// walls the independent maximum positive pushes give a coarser bound.
// Success covers all blocks, including any number of prior contacts.
struct Barrier {
  float rad;
  double limit,high=-1e6;
  long calls=0,possible=0;
  int wall=0;
  void visit(Step a,const vector<Tri*>& list){
    Side out[128];
    bool free=true;
    calls++;
    Step world={{-30000,30000},0,{-30000,30000}};
    int n=hits(a,rad,list,world,out,free);
    if(!n)return;
    double top=-1e6;
    if(n<0){
      top=2.*a.x.h-a.z.l;
      for(auto t:list){
        if(a.y.l>t->high||a.y.h<t->low)continue;
        I d=a.x*t->x+a.y*t->y+a.z*t->z+t->o;
        if(d.l>rad||d.h< -rad)continue;
        I amount={0.f,rad-max(d.l,-rad)};
        top+=2.*(amount*t->x).h-(amount*t->z).l+.02;
      }
      if(top<=limit)n=0;
    }
    int best=0;
    for(int i=0;i<n;i++){
       double p=2.*out[i].x.h-out[i].z.l;
       if(p>top){top=p;best=out[i].u;}
    }
    if(n>=0&&top<=limit){
        possible++;
        if(top>high){high=top;wall=best;}return;
    }
    Step b=a; I *p=&a.x,*q=&b.x;
    if(a.z.w()>p->w()){p=&a.z;q=&b.z;}
    if(a.y.w()>p->w()*6){p=&a.y;q=&b.y;}
    float mid=(p->l+p->h)*.5f;
    if(p->w()<.05||mid<=p->l||mid>=p->h){
       fprintf(stderr,"Excess %d P=%f x%.4f y%.4f z%.4f, w%d\n",n,top,a.x.l,a.y.l,a.z.l,best);
       exit(2);
    }
    p->h=mid;q->l=mid;
    visit(a,list);visit(b,list);
  }
  void check(int low=-3900,int highY=700){
    for(auto &a:alt::candidates){
       auto &b=a.wall;
       if(a.y1<low||a.y0>highY)continue;
       visit({b.x,{float(max(a.y0,low)),float(min(highY,a.y1))},b.z},*b.walls);
    }
    printf("walls r=%g checked %ld, nonempty %ld, max P<=%.6f wall%d\n",rad,calls,possible,high,wall);
  }
};

// Points from the old assisted runs. Keep them as containment tests.
// The end heights here are the raw heights BEFORE snapping to the floor.
bool contains(const V& boxes,Step p){
    return any_of(boxes.begin(),boxes.end(),[&](Step b){return subset(p,b);});
}
void controls(){
    Test first=goals[0];
    Step in={1596.456177f,-2270.000244f,-5740.785645f};
    Step early={2511.548828f,-2032,-5933.045898f};
    assert(contains(run(first,4,2,13,1,2),in));
    assert(contains(run(first,4,5,19,1.999755859375f,5),early));

    Step takeoff={919.082275390625f,-2369.000244140625f,-5597.662109375f};
    assert(contains(origin(takeoff,306.167755f),first.goal));
    Test second={{691.2091064453125f,-2347.314453125f,-5777.87744140625f},
                 301.09320068359375f,-13863,-13863};
    bool included=false;
    for(int q=1;q<=4;q++){
        float depth=second.goal.y.l-takeoff.y.l+q;
        included|=contains(run(second,q,2,1,depth,2),takeoff);
    }
    assert(included);
    // A 71-unit snap from below is allowed by the height tests.
    Step underneath={1068.2669677734375f,-2440,-5629.81396484375f};
    assert(contains(run(first,1,1,0,70.999755859375f,1),underneath));
    puts("Passed containment controls for both supplied descents, the two T11 landings and the below-road quarter.");
}

struct Summary {
    int cells=0,open=0,split=0;
    double least=1e9;
    Step box=none;
    set<int> ids;
    void save(Step p,int floor=0){
        open++;
        unite(box,p);
        if(floor)ids.insert(floor);
    }
    void merge(const Summary& s){
        cells+=s.cells;open+=s.open;split+=s.split;least=min(least,s.least);
        if(s.open)unite(box,s.box);
        ids.insert(s.ids.begin(),s.ids.end());
    }
    void print(const char* name)const{
        printf("%s  cases %d  split %d  open boxes %d",name,cells,split,open);
        if(least<1e9)printf("  P >= %.6f",least);
        if(open)box.show();
        for(int f:ids)printf(" %d",f);
        puts("");fflush(stdout);
    }
};

// The last lift can be a fresh slide launch or an earlier rebound.
// A rebound keeps its timer. Allow an entirely fresh timer at this
// point to avoid falsely excluding a legal lift.
void recent(Summary &c,Test g,int q,int n,bool rebound){
    for(int i=0;i<(rebound?10:1);i++){
        I lift=rebound?I(i,min(9.375f,i+1.f)):I(0);
        for(I depth:{I(0,14),I(14,68),I(68,79.02f)}){
            c.cells++;
            for(auto p:run(g,q,n,I(n-1)-lift,depth,n)){
                V v=rebound?V{p}:origin(p,g.speed.h+2.86f*n);
                for(auto b:v)for(const auto& t:tiles){
                    if(!t.b.y.meets(b.y))continue;
                    if(rebound&&ts[t.id].y<.9848077f)continue;
                    auto z=cut(t.b,b);
                    if(valid(z))c.save(z,t.id);
                }
            }
        }
    }
}

// For n=10..35 the last nine movements are independent of the
// earlier flight once fall and depth are fixed. Grant an unexpired
// timer. If fall>=26.75 every one of the nine is terminal.
void earlier(Summary &c,Test g,int q,I fall,I depth,bool refine){
    c.cells++;
    V v=run(g,q,10,fall,depth,9);
    if(refine&&g.a1-g.a0>511&&any_of(v.begin(),v.end(),[](Step p){return axis(p)<=10950;})){
        c.split++;
        for(int a=g.a0;a<=g.a1;a+=512){
            Test u=g;
            u.a0=a;u.a1=min(a+511,g.a1);
            earlier(c,u,q,fall,depth,false);
        }
        return;
    }
    for(auto p:v){
        c.least=min(c.least,axis(p));
        if(axis(p)<=10950)c.save(p);
    }
}
void survey(Test g){
    // These are landing positions before the next body probes.
    // Check separately whether any wall hit in those probes could
    // bring in an extra landing from outside the box at the same Y.
    for(int up:{30,60}){
        Inverse probe;
        probe.run(g.goal,up,up==60?50:24,.25f,0,0);
        assert(probe.contacts.empty());
    }
    Summary shortLeg[72],mid[112],late[4];
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for(int i=0;i<72;i++)recent(shortLeg[i],g,1+i%4,1+i/8,(i/4)%2);
    Summary fresh,bounced;
    for(int i=0;i<72;i++)((i/4)%2?bounced:fresh).merge(shortLeg[i]);
    fresh.print("1..9 launch");
    bounced.print("1..9 rebound");
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for(int i=0;i<112;i++){
        int d=i/4-1;
        float w=(d>=4&&d<=10)?.5f:1.f;
        for(I depth:{I(0,14),I(14,66),I(66,75),I(75,78),I(78,79.02f)})
            for(float a=d;a<d+1;a+=w)
                earlier(mid[i],g,1+i%4,{a,a+w},depth,true);
    }
    Summary ordinary;
    for(auto &m:mid)ordinary.merge(m);
    ordinary.print("10..35");
    // Even after +37.5, movement 31 is terminal. From movement
    // 36 onwards all six final movements also need a floor poll
    // within 500. This excludes timer wrap and mid-flight resets.
    Summary expired;
    for(int i=0;i<4;i++){
        late[i].cells++;
        for(auto p:run(g,i+1,36,35,{0,79.02f},6))late[i].save(p);
        expired.merge(late[i]);
    }
    expired.print("36+");
    assert(!fresh.open&&!bounced.open&&!ordinary.open&&!expired.open);
}
} // namespace twin
#ifndef TWIN1510_LIBRARY
int main(){
    setup();
    alt::indexBlocks();
    for(const auto& t:ts)if(t.id&&abs(t.y)<.01f)
        assert(abs(t.o)<20000&&abs(t.x)<1.001&&abs(t.z)<1.001);
    for(float r:{50.f,24.f})twin::Barrier{r,10550}.check();
    twin::controls();
    launch1585::build();
    puts("Recorded landing");
    twin::survey(twin::goals[0]);
    puts("Wider landing box");
    twin::survey(twin::goals[1]);
}
#endif
