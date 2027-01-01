// Refine t11_seam.cpp for q85 and q86 with no prior correction.
// Read docs/t11-window.md for the coupled budget and suffix tests.
// Uses t11_east.cpp for the wall, trajectory and yaw restrictions.
// Read docs/t11-clock.md for the scope of these numbers.
#define T11_Q133START_LIBRARY
#include "t11_q133start.cpp"
namespace seam {
using namespace origins;
double airTop=269.975;
constexpr int N=2000,C=980;
double rate(int i){
    double c[23]={.0001,.0005,.0005,.0005,.0006,.0008,.0009,.0010,.0011,.0012,.0014,.0017,.0020,.0026,.0032,.0038,.0044,.0050,.0057,.0067,.008,.011,.014};
    return c[min(22,i)];
}
struct Table{
 double west[N],south[N],gain[26][65];
 Table(){
    for(int j=0;j<N;j++){int a=(j-C)*16-13824;west[j]=-sn(a);south[j]=cs(a);}
    for(int i=1;i<=25;i++)for(int d=-32;d<=32;d++){
       double w=-1e8;
       for(int r=-15;r<=15;r++){
           int yaw=abs(16*d+r);if(yaw>512)continue;
           double t=max(0.,yaw-1.003)/512.;
           double g=1.5*sqrt(1.000005-t*t)-1.34992;
           g+=rate(i)*r+(rate(i)-rate(i-1))*(rate(i)>=rate(i-1)?min(15,15-r):max(0,-r));
           w=max(w,g);
       }
       gain[i][32+d]=w;
    }
 }
};
constexpr int lo=(-7728+13824)/16+C,hi=(-3441+13824)/16+C;
constexpr int budgets[]={0};
constexpr int K=sizeof budgets/sizeof *budgets;
constexpr int maxYaw[]={-6385,-6209,-6049,-5409,-5297,-5185,-5073,-4465,-4369,-4289,-4209,-3633,-3569};
struct Est{
 Table t; double maxv[K][N];
 void test(int m,double hx,double hz,double h){
    int last=m/4+1;assert(last<=25);
    // Price path is a free choice. Only nonnegative prices are used.
    double price[26];price[last]=1;
    for(int i=last;i>=1;i--){
        int a=-13800+int(pow(double(i)/last,1.65)*6500);
        double q=i==last?(m%4)*.25:1.;
        price[i-1]=price[i]+q*(-sn(a)*hx+cs(a)*hz);
        if(price[i-1]<0)return;
    }
    double A[N],B[N];
    fill_n(A,N,-1e8);
    for(auto [i,v]:byYaw){
       auto j=C+i+864;assert(j>=C&&j<=C+24);
       A[j]=price[0]*(v.v.h+.0015)-hx*(hx>0?v.x.l:v.x.h)+hz*(hz>0?v.z.h:v.z.l);
    }
    for(int i=1;i<=last;i++){
       int l=max(C-i*32,lo-(last-i)*32);
       int r=min(C+24+i*32,hi+(last-i)*32);
       fill_n(B,N,-1e8);
       for(int d=-32;d<=32;d++){
           double g=price[i-1]*t.gain[i][d+32];
           #pragma omp simd
           for(int j=l;j<=r;j++)B[j]=max(B[j],A[j-d]+g);
       }
       fill_n(A,N,-1e8);
       for(int j=l;j<=r;j++){
           auto k=(hx*t.west[j]+hz*t.south[j])*(i==last?.25*(m%4):1.);
           double e=k+price[i]-price[i-1];
           int yaw=(j-C)*16-13824;
           double forced=max(0.,max(yaw+13440,-13819-yaw-15)-i*1.01)/512.;
           double top=airTop+.151*i-.75*forced*forced/i;
           double back=max(0.,max(yaw-maxYaw[m-85],-7728-yaw-15)-1.01*(last-i))/512.;
           double slow=h-.16*(last-i)+(last>i?.75*back*back/(last-i):0.);
           // The low nibble contribution is in the price coordinate.
           // The displacement, however, uses raw speed. Retain the
           // largest possible discrepancy when the next price increases.
           A[j]=B[j]+e*(e>0?top:slow)+max(0.,price[i]-price[i-1])*rate(i)*15;
       }
    }
    for(int j=lo;j<=hi;j++){
        // A[j] >= v(last) + hx * W + hz * Z.
        for(int b=0;b<K;b++){
        const double budget=budgets[b];
        double wall=budget*max({0.,-hz,-.865426*hx-.501036*hz+.00001*hypot(hx,hz)})+.022*(abs(hx)+abs(hz))+.00001;
        double v=A[j]+wall-hx*(hx>0?4570.73:4588)-hz*(hz>0?-3261.11:-3251);
        if(hx>0){
           constexpr double slope=154./266;
           double hmove=.25*(t.west[j]+slope*t.south[j]);
           double p=4588*hx+15300./266*hx-3251*hz;
           double extra=max(0.,hz-hx*slope);
           assert(1-hx*hmove-.25*extra*t.south[j]>.9);
           double s=(A[j]+wall-p-extra*49.99)/(1-hx*hmove-.25*extra*t.south[j]);
           v=min(v,s);
        }
        maxv[b][j]=min(max(v,h),maxv[b][j]);
        }
    }
 }
 void check(int m){
    for(auto& row:maxv)fill_n(row,N,airTop+.151*(m/4+1));
    for(double w:{-.040,-.035,-.030,-.025,-.02,-.015,-.010,-.005,0.,.003,.006,.010,.014,.020,.030,.040,.050,.060,.08,.10,.14,.2})
    for(double z:{-.055,-.05,-.045,-.04,-.035,-.030,-.025,-.02,-.015,-.010,-.008,-.006,-.004,-.002,0.,.002,.005,.009,.013,.018,.025,.04})
      for(double cut:{250.,259.,261.,262.,263.,264.})test(m,w,z,cut);
    for(int b=0;b<K;b++){
    double high=0;
    for(int j=lo;j<=hi;j++){
       int a=(j-C)*16-13824;
       if(a>maxYaw[m-85]||a< -7728)continue;
       double v=maxv[b][j];
       if(v<250)v=250;
       v+=.0001;
       if(v*t.south[j]<4*50.00035||v*(266*t.west[j]+154*t.south[j])<4*15290)continue;
       high=max(high,v);
       printf("budget %d m %d yaw %d speed %.5f\n",budgets[b],m,a,v);
    }
    printf("budget %d m %d high %.6f\n",budgets[b],m,high);fflush(stdout);
    }
 }
};
}
int main(int argc,char**argv){
    assert(argc==2||argc==3);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();lip::start=middle::cell(284);
    using namespace seam;
    gains::widthX=.13f;gains::widthZ=.15f;columns=add;
    float incoming=268.89971923828125f;
    if(argc==3){
        incoming=stof(argv[2]);
        assert(incoming>=265.f&&incoming<=268.9f);
        airTop=incoming+1.25;
    }
    project({{259.89111328125f,incoming},dir(173,1533),{0,1}});
    assert(E.v.h<airTop&&E.a.l>=-13819&&E.a.h<=-13440);
    E.show();fflush(stdout);
    Est p;for(int i=85;i<=86;i++)p.check(i);
}
