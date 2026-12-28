// Local over-approximation for one fixed forward braking heading in
// Rory's corner. See pin_survival.md for bounds, scope and exclusions.
// Compile without fast math or contraction. The checks are essential.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Enable assertions and standard IEEE floating point
#endif
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
namespace scan {
float nextf(float x){return nextafterf(x,INFINITY);}
float prevf(float x){return nextafterf(x,-INFINITY);}
struct Box{
 float l,h,b,t;
 bool empty() const {return l>h||b>t;}
 Box clip(float a,float c,float y,float w){return {max(a,l),min(c,h),max(b,y),min(w,t)};}
};
float side(float x,float z){Tri &p=ts[1050];return p.x*x+p.z*z+p.o;}
const float left=1456,front=-2810;

// Check the local branches against the calculator's actual surface table.
// Each triangle test is a conjunction of three signed edge tests. Each
// edge expression is separately monotone in the projected coordinate
// and the height. Therefore its extrema occur among the four corners.
void rangeCheck(int id, float xmin, float xmax, float zmin, float zmax,
                int ymin, int ymax, bool required){
    Tri &t=ts[id];
    int common=7;
    for(float x:{xmin,xmax})for(float z:{zmin,zmax})
    for(float y:{ymin*1.f,ymax*1.f}){
        int bad=0;
        float p=t.proj?-z:x;
        for(int i=0;i<3;i++){
            float det=(t.h[i]-y)*t.du[i]-(t.u[i]-p)*t.dh[i];
            if(t.pos?det>0:det<0)bad|=1<<i;
        }
        if(required)assert(!bad && y>=t.low && y<=t.high);
        common&=bad;
    }
    if(!required)assert(common);
}
void gridCheck(){
    assert(fegetround()==FE_TONEAREST && numeric_limits<float>::is_iec559);
    const Tri &sideWall=ts[1050],&head=ts[894];
    assert(sideWall.y==0 && head.x==0 && head.y==0);
    assert(sideWall.x>.99f && sideWall.x<1 && sideWall.z>-.006f && sideWall.z<0);
    assert(sideWall.o> -1473 && sideWall.o< -1472);
    assert(head.z==prevf(1.f) && head.o==prevf(2810.f));
    assert(ts[893].x==0 && ts[893].y==0 && ts[893].z==1 && ts[893].o==2810);
    assert(ts[891].x<-.99f && ts[891].y==0 && ts[891].z>0);
    assert(ts[891].x*1405+ts[891].z*(-2688)+ts[891].o < -50);
    assert(side(1405,-2883)<-50 && side(1431,-2883)<-24);
    assert(side(1456,-2810)>=0 && side(1456,-2883)<1);
    // Queries are inside these bounds even when a full movement points out.
    // Only 891,893,894,1048,1050,1051 can meet the height tests here.
    for(int x=1384;x<=1578;x++)for(int z=-2883;z<=-2688;z++){
        int order=0;
        for(auto t:grid[box(x,z)].w){
            if(t->low>-1879||t->high< -1915)continue;
            int id=t->id;
            assert(id==891||id==893||id==894||id==1048||id==1050||id==1051);
            if(id==894)order|=1;
            if(id==1050){if(order==1)order|=4;order|=2;}
        }
        if(x>=1405&&x<=1456&&z>=-2860&&z<=-2760)assert(order&1);
        if(x>=1405&&x<=1507&&z>=-2883&&z<=-2810)assert(order&2);
        if(x>=1405&&x<=1456&&z>=-2860&&z<=-2810)assert(order==7);
    }
    rangeCheck(1048,1384,1578,-2883,-2688,-1915,-1879,false);
    rangeCheck(1051,1384,1578,-2883,-2688,-1915,-1879,false);
    rangeCheck(893,1405,1578,-2883,-2688,-1885,-1879,false);
    rangeCheck(893,1431,1578,-2883,-2688,-1915,-1909,false);
    rangeCheck(894,1405,1456,-2883,-2688,-1885,-1879,true);
    rangeCheck(894,1431,1456,-2883,-2688,-1915,-1909,true);
    rangeCheck(1050,1405,1507,-2883,-2810,-1915,-1879,true);
    rangeCheck(1050,1384,1578,nextf(-2810.f),-2688,-1915,-1879,false);
    rangeCheck(894,nextf(1456.f),1578,-2883,-2688,-1915,-1879,false);
    // Even a lower test on the shared edge of 893 and 894 at X<1431
    // cannot supply the missing X correction (both normals point +Z).
    for(float z=-2883;z<=-2688;z=nextf(z)){
        float d=head.z*z+head.o;
        assert(d==z+2810);
        for(float r:{24.f,50.f})if(fabsf(d)<=r)
            assert(z+head.z*(r-d)==-2810+r);
    }
    // The two ordinary floors agree. Their truncated Z gives this Y
    // range on the complete local box, including the sliver below -2810.
    for(int i:{1220,1541}){
        assert(ts[i].x==0 && ts[i].y==ts[1541].y && ts[i].z==ts[1541].z);
        assert(ts[i].y>0 && ts[i].y<1);
        for(int z=-2810;z<=-2759;z++){
            float y=ts[i].floor(1456,z);
            assert(-1945<=y&&y<=-1939);
        }
    }
    for(int a=-32768;a<32768;a++)assert(abs(sn(a))<=1 && abs(cs(a))<=1);
    for(float s=279.f;s<=284.f;s=nextf(s)){
        float v=s-.4f;
        v+=5.3f*fabsf(ts[1541].z);
        assert(v==s+4135/32768.f);
    }
}
using Boxes=vector<Box>;
// Only a full local stay is being tested. A merge can admit extra points.
void add(Boxes &out,Box b){
 b=b.clip(left,1506.1f,nextf(-2811),-2759.9f);
 if(b.empty())return;
 for(auto &x:out)if(b.l<=x.h&&b.h>=x.l&&b.b<=x.t&&b.t>=x.b){
   x={min(x.l,b.l),max(x.h,b.h),min(x.b,b.b),max(x.t,b.t)};
   return;
 }
 out.push_back(b);
}
// Push 1050, optionally with an earlier 894 in the same call. Both
// offsets are evaluated at the uncorrected point. An upper test that
// is the first call (or follows a known lower push) has no r24 filter.
void push(Boxes &out,Box b,int r,bool pair,bool noFilter=false){
 if(b.empty())return;
 auto &s=ts[1050];
 float lo=side(b.l,b.t),hi=side(b.h,b.b);
 if(r==50&&!noFilter){
   if(pair)hi=min(hi,prevf(-24.f));
   else lo=max(lo,nextf(24.f));
 }
 lo=max(lo,-float(r));hi=min(hi,float(r));
 if(lo>hi)return;
 float lz=pair?front+r:b.b,uz=pair?front+r:b.t;
 float z0=lz+s.z*(r-lo),z1=uz+s.z*(r-hi);
 // Expand x + n*(r - (n*x + t*z + o)) before interval evaluation.
 // n is the X normal and t is the negative Z normal. Both resulting
 // coefficients of x and z are positive. Bound the rounding separately.
 double k=s.x,v=s.z,a=1-k*k;
 double minx=a*b.l+k*(r-v*b.b-s.o);
 double maxx=a*b.h+k*(r-v*b.t-s.o);
 float x0=nextafterf((float)(minx-.00024),-INFINITY),x1=nextafterf((float)(maxx+.00024),INFINITY);
 add(out,{x0,x1,z0,z1});
}
// Quarter steps use r24 then r50, the boundary before a new update
// uses the opposite order. See gridCheck for active projection edges.
void step(Boxes &out, Box b,bool pre, bool upper){
 if(b.empty())return;
 float L=left,F=front;
 // z > -2810, x > 1456. No correction.
 add(out,b.clip(nextf(L),1600,nextf(F),-2600));
 // Exact X=1456, Z > -2810. An upper push occurs up to Z=-2760.
 if(b.l<=L&&L<=b.h&&b.t>F&&b.b<=F+50&&upper)
   add(out,{L,L,F+50,F+50});
 if(b.l<=L&&L<=b.h&&b.t>F+50) add(out,b.clip(L,L,nextf(F+50),-2600));
 // x>1456 and -2811<z<=-2810, side or none.
 Box p=b.clip(nextf(L),1600,nextf(F-1),F);
 if(!p.empty()){
   if(side(p.h,p.b)>50)add(out,p);
   if(!pre){
     Boxes low;push(low,p,24,false);
     for(Box h:low)if(upper)push(out,h,50,false,true);
   }
   if(upper)push(out,p,50,false,pre);
 }
 // x<=1456 and z<=-2810, paired contact only.
 if(!pre)push(out,b.clip(1405,L,F-24,F),24,true);
 if(upper)push(out,b.clip(1405,L,F-50,pre?F:prevf(F-24)),50,true,pre);
}

// Regression only. Compare the interval transition against both wall
// calls in motion.h at exact seams and randomly selected Float32 points.
void compare(){
    mt19937 g(1050894);
    int kept=0;
    vector<float> xs, zs;
    for(float x:{1405.f,1406.f,1431.f,1432.f,1456.f,1480.f,1506.f}){
        xs.push_back(prevf(x));xs.push_back(x);xs.push_back(nextf(x));
    }
    for(float z:{-2860.f,-2834.f,-2811.f,-2810.f,-2786.f,-2760.f}){
        zs.push_back(prevf(z));zs.push_back(z);zs.push_back(nextf(z));
    }
    Boxes cover;
    auto verify=[&](float x,float z,float y,bool pre){
        cover.clear();
        step(cover,{x,x,z,z},pre,true);
        int first=pre?50:24, second=pre?24:50;
        wall(x,y+(pre?60:30),z,first,0);
        wall(x,y+(pre?30:60),z,second,0);
        if(x<1456 || x>1506.1f || z<=-2811 || z> -2759.9f)return;
        ++kept;
        assert(any_of(cover.begin(),cover.end(),[=](Box b){
            return b.l<=x&&x<=b.h&&b.b<=z&&z<=b.t;
        }));
    };
    for(float x:xs)for(float z:zs)for(float y:{-1945.f,-1939.f})verify(x,z,y,false);
    for(int n=0;n<1000000;n++){
        float x=1385+(g()%1572864)/8192.f, z=-2882+(g()%786432)/4096.f;
        float y=-1945+(g()%49152)/8192.f;
        verify(x,z,y,false);
        if(x>=1456&&x<=1506.1f&&z>-2811&&z<=-2759.9f)verify(x,z,y,true);
    }
    printf("Raw wall cross-checks staying inside the box %d\n",kept);
}
void localStay(M m){
    auto inside=[&]{
        assert(m.x>=1456 && m.x<=1506.1f && m.z> -2811 && m.z<=-2759.9f);
        assert(m.y>=-1945 && m.y<=-1939 && deck(m.f));
    };
    inside();
    M ref=m;
    Pin p;
    assert(update(ref,p)==0);
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    inside();
    float h;
    m.f=floorAt(m.x,m.y,m.z,h);
    assert(deck(m.f));
    m.s-=.4f;
    m.s+=5.3f*fabsf(ts[m.f].z);
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
    for(int q=1;q<=4;q++){
        m.x+=ts[m.f].y*(vx*.25f);
        m.z+=ts[m.f].y*(vz*.25f);
        wall(m.x,m.y+30,m.z,24,q);
        wall(m.x,m.y+60,m.z,50,q);
        m.f=floorAt(m.x,m.y,m.z,h);
        m.y=h;
        inside();
    }
    assert(m.x==ref.x&&m.y==ref.y&&m.z==ref.z&&m.f==ref.f&&m.s==ref.s);
}
void control(){
    M m{1652.f,-1925.444091796875f,-2614.f,281.507232666015625f,-24544,1541};
    Pin p;
    assert(update(m,p)==0 && p.pairs==1 && p.quarter==4 && p.radius==24);
    assert(m.s==9228564/32768.f && m.x==1479.9906005859375f && m.z==-2786.153564453125f);
    for(int i=2;i<=267;i++){
        localStay(m);
        Pin next;
        assert(update(m,next)==0);
    }
    assert(m.s==315.20001220703125f && m.f==1541 && m.x>1478 && m.x<1481 && m.z< -2785);
    printf("Positive control after 267 updates %.12f\n",m.s);
}
bool glances(int yaw){
 for(int wall:{894,1050})for(int a=yaw;a<yaw+16;a++){
   int d=abs(int(s16(ts[wall].ang-a)));
   if(0x2AAA<=d&&d<=0x5555)return true;
 }
 return false;
}
// s and S endpoints are carried as exact multiples of 1/32768.
int calls;
bool allowSteep;
bool alive(int yaw,int q,int lo,int hi){
 ++calls;
 float s=lo/32768.f,S=hi/32768.f;
 Boxes now,nxt;
 now.push_back({1456,1506.1f,nextf(-2811),-2759.9f});
 bool glance=allowSteep || glances(yaw);
 while(!now.empty()){
  bool pre=q==4;
  if(pre){
    q=0;s+=4135/32768.f;S+=4135/32768.f;
    if(S>=283.1f)return true;
  }else q++;
  float a=sn(yaw),c=cs(yaw),g=ts[1541].y*.25f;
  float dx=g*(a*S),dx1=g*(a*s);
  float dz=g*(c*S),dz1=g*(c*s);
  if(dx>dx1)swap(dx,dx1);
  if(dz>dz1)swap(dz,dz1);
  nxt.clear();
  for(Box b:now){
    if(!pre)b={b.l+dx,b.h+dx1,b.b+dz,b.t+dz1};
    assert(b.l>=1384&&b.h<=1578&&b.b>=-2883&&b.t<=-2688);
    step(nxt,b,pre,q!=4||glance);
  }
  now.swap(nxt);
 }
 return false;
}
struct Result{int hits=0,minv=INT_MAX,maxv=0;};
void analyze(int a,int q,int lo,int hi,Result& res){
 if(!alive(a,q,lo,hi))return;
 if(lo==hi){++res.hits;res.minv=min(res.minv,lo);res.maxv=max(res.maxv,lo);return;}
 int mid=(lo+hi)/2;
 analyze(a,q,lo,mid,res);
 analyze(a,q,mid+1,hi,res);
}
}
static void sweep(bool relaxed){
 using namespace scan;
 calls=0;
 allowSteep=relaxed;
 puts(relaxed?"Allow braking through steep upper hits":"Use the usual upper glancing guard");
 int crossing=0;
 for(int a=-32768;a<32768;a+=16){
  Result res;analyze(a,0,280*32768,280*32768+4134,res);
  if(res.hits)printf("band yaw %d survivors %d first %.12f (%d) last %.12f\n",a,res.hits,res.minv/32768.f,res.minv,res.maxv/32768.f);
  crossing+=res.hits;
 }
 assert(crossing==0);
 printf("crossing %d\n",crossing);
 int total=0,phases=0;
 for(int a=-32768;a<32768;a+=16)for(int q=0;q<=4;q++){
  Result res;analyze(a,q,280*32768,9228564,res);
  if(res.hits)printf("yaw %d q%d survivors %d first %.12f (%d) last %.12f\n",a,q,res.hits,res.minv/32768.f,res.minv,res.maxv/32768.f);
  if(res.hits){
    assert(a==-24544 && res.hits==1 && res.minv==9228564);
    phases|=1<<q;
  }
  total+=res.hits;
 }
 assert(phases==(relaxed?28:24));
 printf("calls %d survivors %d\n",calls,total);
}
int main(){
 init();
 scan::gridCheck();
 scan::compare();
 scan::control();
 sweep(false);
 sweep(true);
}
