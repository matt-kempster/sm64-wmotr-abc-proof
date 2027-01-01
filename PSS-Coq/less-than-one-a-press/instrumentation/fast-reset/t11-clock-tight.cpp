// Ground subdivision for the quarter-84 necessary travel inequality.
// See docs/t11-clock-focus.md. The input floor is from t11-clock-unit.cpp.
#define T11_Q133START_LIBRARY
#include "t11_q133start.cpp"
namespace cutcost {
using namespace origins;
constexpr int width=28000,center=25000;
double zero[400],one[400];
constexpr double r=.293,strictD=15367.9;
double coeff;int lower,upper;
bool unresolved;
double bestMargin;
int critical;
void corner(State p,Position pos,Position u,B v,B yaw,B priorY){
    if(v.h<269.35f)return;
    for(int a=int(yaw.l);a<=int(yaw.h);a++){
        assert(a>=-13819&&a<=-13440);
        int i=a+13819;
        double t=(270.-v.h)*.5;
        assert(t>=0&&t<=1);
        double gap=zero[i]+t*(one[i]-zero[i])-(4588.+u.x.l)-r*(-3251.-u.z.h)-strictD/266+.028;
        if(gap>=0){
            unresolved=true;
            bestMargin=gap;critical=a;
        }
    }
}
struct DP {double d[width][32];};
void travel(){
  constexpr int m=84;
  DP *A=new DP,*B=new DP;
  const int last=m/4+1;
  double S=270,step=2,mix[1025];
  constexpr int lo=-13819,hi=-13440;
  for(int j=-512;j<=512;j++){
      double dot=0;
      for(int b=0;b<4096;b++){
          double s=fabs(sn(b*16)),c=cs(b*16);
          if(c<=0||512*s<abs(j)-(j<0?.002:1.002))continue;
          double f=s==0?1.:min(1.,(abs(j)+(j<0?1.002:.002))/(512*s));
          dot=max(dot,c*f);
      }
      mix[j+512]=(.16+1.349965-1.5*dot)/step;
      assert(mix[j+512]>=0&&mix[j+512]<=1);
  }
  // Backward recurrence, one row per integer yaw. Linear interpolation
  // between adjacent speeds bounds a maximum of affine functions above.
  for(int i=last;i>0;i--){
      int l=max(lo-512*i,lower-512*(last-i)),h=min(hi+512*i,upper+512*(last-i));
      for(int q=l;q<=h;q++){
          double w=-sn(q),z=cs(q);
          double c=w+r*z;
          if(i==last) {
              // No earlier quarter of movement 22 is counted for m=84,
              // and weight the crossing quarter separately.
              c=(c*(m%4)+w+(154./266)*z+coeff*z)*.25;
          }
          c=max(0.,c);
          for(int n=0;n<=i+2;n++){
              double v=S+i*.16-n*step;
              auto&t=A->d[q+center][n];
              if(i==last)t=-coeff*50.00035;
              t+=v*c;
          }
      }
      int a=max(lo-512*(i-1),l-512),b=min(hi+512*(i-1),h+512);
      for(int q=a;q<=b;q++){
          double* row=B->d[q+center];fill_n(row,i+2,-1e8);
          for(int j=max(-512,l-q);j<=min(512,h-q);j++){
              const double* col=A->d[q+center+j];double t=mix[j+512];
              #pragma omp simd
              for(int k=0;k<i+2;k++)row[k]=max(row[k],col[k]+t*(col[k+1]-col[k])+1e-10);
          }
      }
      swap(A,B);
  }
  double coarse=-1e9;
  for(int a=lo;a<=hi;a++){
      auto row=A->d[a+center];
      zero[a-lo]=row[0];one[a-lo]=row[1];assert(row[0]>=row[1]);
      double slow=row[0]+(S-269.35f)/step*(row[1]-row[0])-(4588.+427.94)-r*(-3251.+5704.21)-strictD/266+.028;
      coarse=max(coarse,slow);assert(slow<0);
  }
  printf("quarter 84 coarse allowance %.9f\n",coarse);
  delete A;delete B;
}
float incumbent=268.84356689453125f;
State cheapest{0,{0,0,0,0},0};
int bestYaw;double bestGap;
// Ground boxes that fail the escape or travel test can be closed as a
// whole. Only ambiguous boxes need more speed, turn or magnitude splits.
void refine(State p) {
    if(p.speed.l>=incumbent)return;
    auto [x,z]=p.slide();
    if(norm(x,z).h<269.35f)return;
    unresolved=false;
    bool done=accepted(p);
    if(done&&!unresolved)return;
    auto [u,d,v]=p;
    float r=3*(u.h-u.l),s=.1f*u.h*v.h*min(1.f,(d.b-d.a)*.0016f),m=.08f*u.h*(v.h-v.l);
    float cut=(u.l+u.h)*.5f,half=(v.l+v.h)*.5f;
    if(cut>=u.h)cut=nextafterf(u.h,-INFINITY);
    if(half>=v.h)half=nextafterf(v.h,-INFINITY);
    if(r>=max(s,m)&&u.l<u.h){
        refine({{u.l,cut},d,v});refine({{nextafterf(cut,INFINITY),u.h},d,v});return;
    }
    if(s>=m&&d.a<d.b){
        int k=(d.a+d.b)/2;
        refine({u,dir(d.a,k),v});refine({u,dir(k+1,d.b),v});return;
    }
    if(v.l<v.h){
        refine({u,d,{nextafterf(half,INFINITY),v.h}});refine({u,d,{v.l,half}});return;
    }
    assert(u.l==u.h&&v.l==v.h&&d.a==d.b&&done);
    incumbent=p.speed.l;cheapest=p;bestYaw=critical;bestGap=bestMargin;

}
void scan(){
    for(int j=0;j<1024;j++)assert(gArctanTable[j]<=gArctanTable[j+1]);
    widthX=.045f;widthZ=.08f;columns=cutcost::corner;
    travel();
    refine({{268.812896728515625f,nextafterf(incumbent,0.f)},dir(173,1533),{0,1}});
    printf("last excluded %.15f\n",nextafterf(incumbent,0.f));
    printf("incoming first unresolved %.15f yaw %d bin %d mag %.12f margin %.9f\n",incumbent,bestYaw,cheapest.d.a,cheapest.mag.l,bestGap);
}
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    using cutcost::incumbent;
    using cutcost::coeff;
    int start=-7728;
    for(int last:{-7409,-7393,-7377,-3441}){
        cutcost::lower=start;cutcost::upper=last;
        coeff=last<=-7393?31.:25.;
        incumbent=268.84356689453125f;
        printf("yaw [%d,%d] weight %.1f\n",start,last,coeff);
        cutcost::scan();
        assert(incumbent>=268.83251953125f);
        start=last+1;
    }
}
