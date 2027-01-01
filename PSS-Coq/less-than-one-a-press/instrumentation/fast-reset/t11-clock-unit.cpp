// Necessary travel to the pillar corner through quarter 84.
// See docs/t11-clock.md. Depends on the t11_east.cpp wall tests.
#define T11_Q133START_LIBRARY
#include "t11_q133start.cpp"
namespace cutcost {
using namespace origins;
constexpr int width=28000,center=25000;
void record(State p,Position pos,Position u,B v,B yaw,B priorY){
    if(v.h<269.35f)return;
    for(int x=int(pos.x.l);x<=int(pos.x.h);x++)
    for(int z=int(pos.z.l);z<=int(pos.z.h);z++){
        float h,g;
        int id=floorAt(x,priorY.l,z,h);
        assert(id&&id==floorAt(x,priorY.h,z,g));
        if(priorY.l>h+100.f)continue;
        for(int ya=int(yaw.l);ya<=int(yaw.h);ya++)
            byYaw[ya].add(u.x,h,u.z,v,yaw);
    }
}
struct DP {double d[width][32];};
double check(int m,double r,double coeff){
  assert(m>=79 && m<=84);
  DP *A=new DP,*B=new DP;
  const int last=m/4+1;
  double S=270,step=2,mix[1025];
  int lo=byYaw.begin()->first,hi=byYaw.rbegin()->first;
  for(int j=-512;j<=512;j++){
      double raw=max(0.,abs(j)-1.003)/512.;
      mix[j+512]=(.16+1.34992-1.5*sqrt(1.000005-raw*raw))/step;
      assert(mix[j+512]>=0&&mix[j+512]<=1);
  }
  // Backward recurrence, one row per integer yaw. Linear interpolation
  // between adjacent speeds bounds a maximum of affine functions above.
  for(int i=last;i>0;i--){
      int l=max(lo-512*i,-7728-512*(last-i)),h=min(hi+512*i,-3441+512*(last-i));
      for(int q=l;q<=h;q++){
          double w=-sn(q),z=cs(q);
          double c=w+r*z;
          if(i==last) {
              // Include the zero to three quarters before the final cut,
              // and weight the crossing quarter separately.
              c=(c*(m%4)+w+(154./266)*z+coeff*z)*.25;
          }
          c=max(0.,c);
          for(int n=0;n<=i+2;n++){
              double v=S+i*.16-n*step;
              auto&t=A->d[q+center][n];
              if(i==last)t=-coeff*49.999;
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
  double margin=-1e9,coarse=-1e9;int angle=0;
  for(auto& [a,e]:byYaw){
      assert(e.v.h<=270&&e.v.h>268);
      double t=(S-e.v.h)/step;assert(t>=0&&t<=1);
      auto row=A->d[a+center];double p=row[0]+t*(row[1]-row[0]);
      double slow=row[0]+(S-269.35f)/step*(row[1]-row[0])-(4588.+427.94)-r*(-3251.+5704.21)-15300./266+.082*hypot(1.,r)+1e-5;
      double gap=p-(4588.+e.x.l)-r*(-3251.-e.z.h)-15300./266+.082*hypot(1.,r)+1e-5;
      coarse=max(coarse,slow);
      assert(slow<0);
      if(gap>margin){margin=gap;angle=a;}
  }
  printf("quarter %d maximum margin %.9f yaw %d slow allowance %.9f\n",m,margin,angle,coarse);
  delete A;delete B;return margin;
}
void refine(State p) {
    auto [x,z]=p.slide();
    if(norm(x,z).h<269.35f)return;
    if(accepted(p))return;
    auto [u,d,v]=p;
    float r=3*(u.h-u.l),s=.1f*u.h*v.h*min(1.f,(d.b-d.a)*.0016f),m=.08f*u.h*(v.h-v.l);
    float cut=(u.l+u.h)*.5f,half=(v.l+v.h)*.5f;
    if(r>=max(s,m)&&cut>u.l&&cut<u.h){
        refine({{u.l,cut},d,v});refine({{nextafterf(cut,INFINITY),u.h},d,v});return;
    }
    if(s>=m&&d.a<d.b){
        int k=(d.a+d.b)/2;
        refine({u,dir(d.a,k),v});refine({u,dir(k+1,d.b),v});return;
    }
    assert(half>v.l&&half<v.h);
    refine({u,d,{v.l,half}});refine({u,d,{nextafterf(half,INFINITY),v.h}});
}
void scan(float upper,bool adjacent){
    byYaw.clear();E=Envelope{};
    printf("incoming %.15f\n",upper);
    for(int j=0;j<1024;j++)assert(gArctanTable[j]<=gArctanTable[j+1]);
    widthX=.045f;widthZ=.08f;columns=cutcost::record;
    refine({{259.89111328125f,upper},dir(173,1533),{0,1}});
    E.show();

    Envelope h;h.hits=1;h.x=427.94f;h.z=-5704.21f;h.v=269.35f;
    for(int a=-13819;a<=-13440;a++)if(!byYaw.count(a))byYaw[a]=h;
    if(!adjacent)for(int m=79;m<=83;m++)assert(check(m,.289,28.)<0);
    double d=check(84,.289,28.);
    assert(adjacent?d>0:d<0);

}
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    constexpr float bound=268.807647705078125f;
    cutcost::scan(bound,false);
    cutcost::scan(nextafterf(bound,INFINITY),true);
}
