// Necessary travel to the pillar corner through quarter 84.
// See docs/t11-clock.md. Depends on the t11_east.cpp wall tests.
#define T11_Q133START_LIBRARY
#include "t11_q133start.cpp"
namespace cutcost {
using namespace origins;
constexpr int maxB=1800,mid=900;
constexpr double S=271.10,inc=.4,step=2.0;
struct DP{ double v[maxB][40]; };
struct Price {
 DP *one,*two;
 double wx[maxB],zz[maxB],h[23][65];
 Price():one(new DP),two(new DP){
   for(int i=0;i<maxB;i++){int a=(i-mid)*16-13824;wx[i]=-sn(a);zz[i]=cs(a);}
   double rates[23]={.0001,.0005,.0005,.0005,.0006,.0008,.0009,.0010,.0011,.0012,.0014,.0017,.0020,.0026,.0032,.0038,.0044,.0050,.0057,.0067,.008,.011,.014};
   for(int i=1;i<=22;i++)for(int j=-32;j<=32;j++){
       // The speed coordinate includes rates[i] times the residual
       // within a 16-yaw bin. Bound the change in this coordinate.
       double gain=-1e6;
       for(int r=-15;r<=15;r++){
           int d=abs(16*j+r);
           if(d>512)continue;
           double s=max(0.,d-1.003)/512.;
           double b=1.5*sqrt(1.000005-s*s)-1.34992;
           b+=rates[i]*r+(rates[i]-rates[i-1])*(rates[i]>=rates[i-1]?min(15,15-r):max(0,-r));
           gain=max(gain,b);
       }
       h[i][j+32]=(inc-gain)/step;
       assert(h[i][j+32]>=0&&h[i][j+32]<=1);
   }
 }
 ~Price(){delete one;delete two;}
 double bound(int m, double r, double at, bool detail=false){
    constexpr double slope=154./266;
    assert(m>=79&&m<=84&&r>=0&&r<=slope&&at>=0);
    int last=m/4+1;
    int left=mid,right=mid+24;
    for(int i=last;i>=1;i--){
       double top=S+i*inc;
       for(int j=left-i*32;j<=right+i*32;j++){
          int a=(j-mid)*16-13824;
          // Coefficients in W = -X and Z projected from takeoff.
          // Discount Z through m, then use the rear plane at m+1.
          double vec=max(0.,wx[j]+r*zz[j])*.25*clamp(m+4-i*4,0,4);
          if(i==last)vec+=.25*max(0.,wx[j]+slope*zz[j]);
          for(int k=0;k<=i+7;k++){
             double v=top-k*step;
             double &val=one->v[j][k];
             if(i==last){
                 // Charge the needed Z advance. In bins where it can be
                 // large enough, this affine term is increasing in speed.
                 val=at*(v*zz[j]*.25-49.99);
                 if(a<-7728||a>-3441||top*zz[j]<4*49.99)val=-1e9;
             }
             val+=vec*v;
          }
       }
       for(int j=left-32*(i-1);j<=right+32*(i-1);j++){
          auto* row=two->v[j];fill_n(row,i+7,-1e9);
          for(int d=-32;d<=32;d++){
              auto* src=one->v[j+d];
              double mix=h[i][32+d];
              #pragma omp simd
              for(int k=0;k<i+7;k++)row[k]=max(row[k],(1-mix)*src[k]+mix*src[k+1]+1e-10);
          }
       }
       swap(one,two);
    }
    double ans=-1e9;
    for(auto& [a,e]:byYaw){
        double selector=(S-e.v.h-.0015)/step;
        int k=int(selector),j=mid+a+864-(a>=0?4096:0);
        assert(selector>=0&&selector<7&&j>=left&&j<=right);
        auto u=one->v[j];
        double v=u[k]+(selector-k)*(u[k+1]-u[k]);
        // Two terminal requirements are combined. First the crossing
        // step must cover 49.99 in Z. Second the prior point has
        // Z < -3251 and the new point lies behind the diagonal.
        double excess=v-(4588+e.x.l)-r*(-3251-e.z.h)-15300./266.+.082*hypot(1.,r)+1e-5;
        if(detail&&a<0)printf("yaw %d v %.4f excess %.7f\n",a*16,e.v.h,excess);
        ans=max(ans,excess);
    }
    return ans;
 }
};
void refine(State p) {
    auto [x,z]=p.slide();
    if(norm(x,z).h<269.10f)return;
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
void scan(float upper){
    for(int j=0;j<1024;j++)assert(gArctanTable[j]<=gArctanTable[j+1]);
    widthX=.06f;widthZ=.10f;columns=add;
    Envelope h;h.hits=1;h.x=427.94f;h.z=-5704.21f;h.v=269.10f;
    // A second copy of the same headings is indexed one full turn later.
    // Below the coarse speed ceiling the whole earlier position box suffices.
    for(int a=-864;a<=-840;a++)byYaw[a+4096]=h;
    refine({{259.89111328125f,upper},dir(173,1533),{0,1}});
    E.show();
    for(int m=79;m<=84;m++){
       Price p;
       const double d=p.bound(m,.29,28.,m==84);
       printf("quarter %d margin %.7f\n",m,d);
       assert(d<0);

    }
}
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    cutcost::scan(268.70f);
}
