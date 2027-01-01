// West passage from the 1033 patch. See docs/t11-west.md.
#define T11_PRICE_LIBRARY
#include "t11_price.cpp"
namespace western{
using namespace price;
enum Kind {RAW,FRONT,LOOP};
struct Weights { double a,b,c,p,s,z=1,t=0,d=0; };
struct Guard {
    Flight& f;
    // Adjust v by a movement-dependent rate times the low four yaw bits.
    double gain[66][65]{};
    Guard(Flight& g):f(g){
      auto rate=[](int i){
         double a[]={.0001,.0002,.0003,.00045,.00055,.0007,.00085,.001,.0012,.00135,.0015,.0017,.0019,.0021,.0023,.0026,.0029,.0032,.0035,.0039,.0043,.0047,.005,.007,.0069,.0066,.0063,.006,.0058,.0055,.0052,.005,.0047,.0045};
         return i<34?a[i]:max(.0001,.0045-.00022*(i-33));
      };
      for(int i=1;i<=f.e;i++)for(int j=-32;j<=32;j++){
         double best=-1e9;
         for(int u=-15;u<=15;u++){
            int d=abs(16*j+u);
            if(d>512)continue;
            double cost=max(0.,d-1.003)/512.;
            double extra=rate(i)*u+(rate(i)-rate(i-1))*(rate(i)>=rate(i-1)?min(15,15-u):max(0,-u));
            best=max(best,1.5*sqrt(1.000005-cost*cost)-1.34992+extra);
         }
         gain[i][j+32]=best;
      }
    }
    double score(int q,Kind mode,Weights w){
      auto [A,B,C,P,S,z,T,D]=w;
      int b=f.b,e=f.e,m=f.m;
      auto r=f.h;
      assert(P<=0&&P>-.5&&A>=0&&B>=0&&C>.01&&z>0&&z<=1);
      assert(B<=C&&P==S&&C==1&&z==1&&abs(P)<.1);
      // With W=-X price W(q)>=4895 and Z(q-1)<=-3300. Up to q92
      // the ordinary first crossing is priced before its air pushes.
      // From 93 we use the post-push endpoint and all normal directions.
      double need=(A-P)*4895+(C-B)*3300;
      double pay=q>92?max(hypot(A,C),hypot(P,C)):.499*C;
      // An earlier hit on 1396 or 1397 makes this a different test.
      // Reach raw W>=4875, Z>=-3251, then Z<=-3300 with <=19 left.
      if(mode==FRONT){
         need+=-20*(A-P)+49*B;
         pay=19./116*hypot(P,C);
      }
      // First east, then west. Include the intermediate 301 W change.
      if(mode==LOOP){
         assert(T>=A&&D<=0);
         need+=(T-A)*301;
         pay=max({hypot(A,B),hypot(T,D),hypot(T,C),hypot(P,C)});
      }
      assert(r.p==132&&r.n==25&&r.lo>=-970);
      need+=(P-S)*(P>S?5895:6819)+(C-z)*(C>z?r.lo:r.hi);
      need+=S*6385+z*5770-117.001*hypot(S,z)+(1-z)*r.dz;
      need-=116*pay+2*max({hypot(A,B),hypot(A,C),hypot(P,C),hypot(S,1.),pay});
      int l=price::left-32*e,h=price::right+32*e;
      auto& [old,H,W,F]=price::data;
      auto L=f.L;
      // Freefall allows the disk of sideways and forward choices, but
      // not a new facing. Positive speed gain is at most .151.
      int n=m-e;
      auto* post=&f.w.a;auto* prev=&f.w.b;auto&tmp=f.w.t;
      for(int k=l;k<=h;k++){
         double dot=max(0.,S*W[k]+z*F[k]);
         double side=abs(S*F[k]-z*W[k])*10.001;
         double bonus=0;
         for(int j=1;j<=n;j++){
            double c=1.5*j*dot;
            bonus+=min(side,1.000002*hypot(c,side)-c)+dot*.151*j;
         }
         post->lo[1][k]=n*dot*L[e]+bonus;
         post->hi[1][k]=n*dot*H[e]+bonus;
      }
      for(int i=e;i>=1;i--){
         int start=4*i-3,end=i==b?r.p:4*i;
         auto steps=[&](int pos){return .25*clamp(pos-start+1,0,end-start+1);};
         double at=steps(q),prior=steps(q-1),len=steps(end);
         double wx=A*at+P*(len-at);
         double dz=B*prior+C*(len-prior);
         if(mode==FRONT)dz=B*at+C*(len-at);
         if(mode==LOOP){wx=T*at+P*(len-at);dz=D*prior+C*(len-prior);}
         if(i>b){wx=S;dz=1;}
         for(int phase=0;phase<2;phase++){
            bool loop=phase==0;
            if(loop&&(mode!=LOOP||start>q-4))continue;
            if(!loop&&mode==LOOP&&end<79)continue;
            bool stay=!loop||end<q-4;
            bool cross=loop&&end>=79;
            double *u=tmp.lo[phase],*v=tmp.hi[phase];
            int r0=(q+3)/4;
            for(int k=l;k<=h;k++){
               int yaw=(k-price::C)*16-13824;
               if(mode==RAW&&i==r0&&q<=92&&yaw>=(q<=88?-7168:q==89?-6464:-5968)){
                   u[k]=v[k]=-inf;continue;
               }
               double d=(loop?A:wx)*W[k]+(loop?B:dz)*F[k];
               u[k]=stay?post->lo[phase][k]+d*L[i]:-inf;
               v[k]=stay?post->hi[phase][k]+d*(d>=0?H[i]:L[i]):-inf;
               if(cross){
                  double src=wx*W[k]+dz*F[k];
                  double delta=(A-T)*W[k]+(B-D)*F[k];
                  double x=src+delta*(delta>0?steps(q-4):steps(max(start,79)));
                  u[k]=max(u[k],post->lo[1][k]+x*L[i]);
                  v[k]=max(v[k],post->hi[1][k]+x*(x>=0?H[i]:L[i]));
               }
            }
            double *o=prev->lo[phase],*p=prev->hi[phase];
            fill(o+l+32,o+h-31,-inf);fill(p+l+32,p+h-31,-inf);
            for(int j=-32;j<=32;j++){
               double g=gain[i][j+32];
               double x=(L[i-1]+g-L[i])/(H[i]-L[i]);
               double y=(H[i-1]+g-L[i])/(H[i]-L[i]);
               #pragma omp simd
               for(int k=l+32;k<=h-32;k++){
                   double a=u[k+j],d=v[k+j]-a;
                   o[k]=max(o[k],a+x*d);
                   p[k]=max(p[k],a+y*d);
               }
            }
         }
         swap(post,prev);l+=32;h-=32;
      }
      double best=999; int phase=mode==LOOP?0:1;
      for(auto t:entries){
         double target=need+A*t.x-B*t.z-1.e-5;
         for(int k=t.a;k<=t.b;k++){
            double a=post->lo[phase][k],d=post->hi[phase][k]-a;
            if(a<=-inf/2)continue;
            assert(d>=0);
            if(d<1.e-9){if(a>=target-.000001)best=min(best,260.);continue;}
            double value=max(L[0],L[0]+(H[0]-L[0])*(target-a)/d)-.0015;
            if(value<=t.s+.00001)best=min(value,best);
         }
      }
      return best;
    }
};
void run(){
    T.init();price::data.init();
    auto a=timings(269.957,25.55,-2398.25,-2394.03);

    struct Result{
       double rows[27][3]{};
    };
    Result result[20]{};
    vector<array<double,2>> earlier(a.size());
    #pragma omp parallel for num_threads(2) schedule(dynamic)
    for(int j=0;j<int(a.size());j++){
      auto r=a[j];
      if(r.p>132)continue;
      r.dz+=1.9*4825./456;
      Workspace w; Flight f(r,1,w);
      if(r.p<=131){
         // Recompute directly for either crossing band. No starting
         // price from an earlier crossing or a different side is needed.
         for(int window:{0,1}){
           f.fp=window?89:82;f.lp=window?109:88;
           for(auto c:price::west)earlier[j][window]=max(earlier[j][window],f.score(c));
         }
         continue;
      }
      assert(12<=r.k&&r.k<=19);
      auto& row=result[r.k];
      Guard g(f);
      for(int q=83;q<=109;q++){
        double A=q<=86?2:q==87?1.54:q==88?1.175:q==89?.925:q==90?.85:q==91?.7625:q==92?.72:q==93?.60:.48;
        double B=q<=86?.6:q==87?.47:q==88?.09:0;
        Weights weights={A,B,1,-.08,-.08};
        double* out=row.rows[q-83];
        out[0]=g.score(q,RAW,weights);
        out[1]=q<=92?g.score(q,FRONT,weights):999;
        out[2]=q<=92?g.score(q,LOOP,{1.04,.198,1,-.07,-.07,1,1.64,-2.06}):999;
      }
    }
    double s131=999,s132=999;
    printf("p n k q ordinary earlier-face east-first\n");
    for(int k=12;k<=19;k++){
       auto& row=result[k];
       for(int q=83;q<=109;q++){
          auto* p=row.rows[q-83];
          printf("132 25 %d %d %.9f %.9f %.9f\n",k,q,p[0],p[1],p[2]);
          for(int j=0;j<3;j++)s132=min(s132,p[j]);
       }
    }
    printf("p n k W82 W89\n");
    for(size_t j=0;j<a.size();j++)if(a[j].p<=131){
        auto p=earlier[j];
        printf("%d %d %d %.9f %.9f\n",a[j].p,a[j].n,a[j].k,p[0],p[1]);
        s131=min({s131,p[0],p[1]});
    }
    printf("131 %.9f 132 %.9f\n",s131,s132);
    fflush(stdout);assert(s131>268.2863&&s132>268.4815);
    for(double bottom:{s131,s132})trade::bound((floor(bottom*1.e5)-1)*.00001,268.89971923828125f);
}
}
int main(int argc,char** argv){
    assert(argc==3);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);price::read_entries(argv[2]);western::run();
}
