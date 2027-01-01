// Cost of keeping above the last road through air quarter 132.
// Static dynamics only. All angular choices are enlarged to the unit disk.
#define T11_Q133START_LIBRARY
#include "t11_q133start.cpp"
namespace late {
using namespace lip;
constexpr int N=2400,C=1200,H=33,L=52;
constexpr double spacing=2,base=271.10,inc=.40;
double rate(int i){
  double ahead[]={.0001,.0001,.0002,.0003,.0005,.0006,.0007,.0009,.0011,.0013,.0015,.0017,.0019,.0022,.0026,.0031,.0035,.004,.0044,.0050,.0055,.0063,.007,.0135,.013,.0125,.012,.0115,.0107,.010,.0094,.0087,.0079,.007};
  return ahead[i];
}
struct Shift {int j; double mix;};
struct Table {
 double west[N],south[N];Shift D[H+1][65];
 Table(){
   for(int n=0;n<N;n++){int a=-13824+16*(n-C);west[n]=-sn(a);south[n]=cs(a);}
   for(int i=1;i<=H;i++)for(int j=-32;j<=32;j++){
     double win=-100;
     for(int r=-15;r<=15;r++){
       int turn=abs(16*j+r);if(turn>512)continue;
       double need=max(0.,turn-1.003)/512.;
       double slack=rate(i)*r+(rate(i)-rate(i-1))*(rate(i)>=rate(i-1)?min(15,15-r):max(0,-r));
       win=max(win,1.5*sqrt(1.000005-need*need)-1.34992+slack);
     }
     double w=(inc-win)/spacing;
     assert(w>=0&&w<=1);D[i][j+32]={j,w};
   }
 }
};
struct Values {
 double v[N][L];
};
struct Entry{
 double x=427.944,y=-2398.19,z=-5710.89,s=270.961;
 int lo=-13819,hi=-13762;
};
double zgoal(double y){
 double h=y-1734;
 for(int z=-1500;z<0;z++){
   for(int f:{1410,1417,1585})if(ts[f].floor(-6385,z)<h+.001)return z-1.;
 }abort();
}
struct Weight {double x,z;};
vector<Entry> stages;
struct Study {
 Values *prior,*next;
 Study():prior(new Values{}),next(new Values{}){}
 ~Study(){delete prior;delete next;}
 int yr=-32000,yl=32000;
 double price(const Table&t,int q,Weight w,double side){
   int left=C-2,right=C+24;
   for(int k=left-32*H;k<=right+32*H;k++)fill_n(next->v[k],L,0.);
   for(int i=H;i>=1;i--){
     double front=.25*clamp(q-4*i+4,0,4);
     double back=.25*clamp(4*i-q+1,0,4);
     double extra=.25*clamp(q+1-4*i+4,0,4)-front;
     double arm=.25*clamp(4*i-q-1,0,4);
     double bx=w.x*front+(side>0?side*(-ts[1397].x)*extra:0.);
     double bz=w.z*front+(side>0?back+(back-arm)*side*ts[1397].z:side==-2?1-front:side<0?arm:back);
     double top=base+i*inc;
     for(int k=left-32*i;k<=right+32*i;k++){
       double p=max(0.,bx*t.west[k]+bz*t.south[k]);
       auto* v=next->v[k];
       int yaw=-13824+16*(k-C);
       for(int n=0;n<=i+12;n++)v[n]+=p*(top-spacing*n);
       if(i==(q+3)/4&&(yaw+15<yr||yaw>yl))fill_n(v,i+13,-1e12);
     }
     int l=left-32*(i-1),r=right+32*(i-1);
     for(int k=l;k<=r;k++){
       auto* out=prior->v[k];fill_n(out,i+12,-1e12);
       for(auto d:t.D[i]){
         double a=1-d.mix,b=d.mix;
         auto* in=next->v[k+d.j];
         #pragma omp simd
         for(int n=0;n<i+12;n++)out[n]=max(out[n],a*in[n]+b*in[n+1]+1e-10);
       }
     }
     swap(next,prior);
   }

   double worst=-1e10;
   for(auto e:stages){
     double step=(base-e.s-15*rate(0))/spacing;
     int u=int(step);assert(step>=0&&step<=10);
     double best=-1e12;
     int l=C+((e.lo+13824)>>4),r=C+((e.hi+13824)>>4);
     assert(l>=left&&r<=right);
     for(int k=l;k<=r;k++)
        best=max(best,next->v[k][u]+(step-u)*(next->v[k][u+1]-next->v[k][u]));
     double bonus=side>0?side*(-ts[1397].x*4895-ts[1397].z*3300+ts[1397].o-49.99):
           side==-2?20*w.x-49*w.z:side<0?49.:0.;
     double gap=best+1e-5-w.x*(4895+e.x)-w.z*(-3300-e.z)-(zgoal(e.y)+3300)+bonus;
     worst=max(worst,gap);
   }
   return worst;
 }
};
void run(){
 for(auto [key,b]:origins::byColumn){
   auto [f,x,z]=key;
   assert(f==1028&&b.y.l==b.y.h);
   stages.push_back({b.x.l,b.y.h,b.z.h,b.v.h,(int)b.a.l,(int)b.a.h});
 }
 Table t;Study s;
 for(int n=83;n<=98;n++){
   for(double side:{0.,.498,-1.,-2.}){
     bool pair=n==87||n==88||n==90;
     if(side==0&&pair)continue;
     if((side==.498||side==-1)&&!pair)continue;
     Weight w=n<=86?Weight{4,1.7}:n==87?Weight{1.54,.47}:n<=89?Weight{.637,.03}:Weight{.44,0};
     auto gap=s.price(t,n,w,side);
     double allowance=side==-2?19:n<=89?4:n<=92?58:116;
     double err=2*max(1.,hypot(w.x,w.z+1));
     printf("q%d mode %.3f gap %.6f with corrections %.6f\n",n,side,gap,gap+allowance+err);
     assert(gap+allowance+err<0);
     fflush(stdout);
   }
 }
}
}
int main(int argc,char**argv){
 assert(argc==2);init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
 lip::start=middle::cell(284);origins::scan();late::run();
}
