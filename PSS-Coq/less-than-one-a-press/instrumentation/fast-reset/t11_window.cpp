// Follow every admissible 1033 turn from the diagonal shortcut to the pickup.
// Same 102 clocks and input patch as t11_price.cpp. See docs/t11-window.md.
#define T11_ROAD_LIBRARY
#include "t11_road.cpp"
namespace window {
using namespace road;
constexpr int N=2700,C=1350;
constexpr double INF=1e9;
constexpr int budgets[]={0,10,20,30,40,50,60,70,80,90,100,110,116};
constexpr int K=sizeof budgets/sizeof *budgets;
constexpr int first=85,last=97,M=last-first+1;
struct Point {int j;double speed,remain;};
vector<Point> precursors[M];
double W[N],Z[N],gain[65];
bool portal=false;
void setup(const char* table){
   for(int j=0;j<N;j++){int a=(j-C)*16-7680; W[j]=-sn(a);Z[j]=cs(a);}
   for(int d=-32;d<=32;d++){
      double top=-3.;
      for(int dr=-15;dr<=15;dr++){
          int a=abs(d*16+dr);
          if(a>512)continue;
          double u=max(0.,a-1.003)/512;
          top=max(top,1.5*sqrt(1.000005-u*u)-1.34992+.002*dr);
      }
      gain[d+32]=top;
   }
   ifstream f(table);string line;int counts[M][K]{};
   while(getline(f,line)){
      int b,m,y;double v;
      if(sscanf(line.c_str(),"budget %d m %d yaw %d speed %lf",&b,&m,&y,&v)!=4)continue;
      int bi=find(begin(budgets),end(budgets),b)-budgets;
      assert(bi<K&&m>=first&&m<=last&&y%16==0&&y>=-7728&&y<=-3440&&v>0&&v<270);
      counts[m-first][bi]++;
      precursors[m-first].push_back({C+(y+7680)/16,v+.0301,116.-(bi?budgets[bi-1]:0)});
   }
   if(portal){
       assert(counts[0][0]&&counts[1][0]);
       for(int j=0;j<M;j++)for(int k=0;k<K;k++)if(j>1||k)assert(!counts[j][k]);
   }else for(auto& row:counts)for(int i:row)assert(i>0);
}
struct Line{double a[2][N],b[2][N];};
struct Desk{Line p,q,t;};
struct Price{double tx,tz,bx,bz,sx,nz,dd;};
struct Test{
    Timing h;
    int b,e,r,joint=7;
    double L[65],H[65],g0[65][65],g1[65][65];
    Desk& desk;
    Test(Timing v,Desk& d):h(v),b((h.p+3)/4),e(b+h.k),r(h.n-h.k),desk(d){
        Engine limit(h);
        for(int i=22;i<=e;i++){
            double extra=0;
            for(int j=b+1;j<=b+h.n;++j)extra+=j<i?2.86*(i-j):.16*(j-i);
            double need=(5653-h.hi-.7*r-extra-2.)/h.n;
            H[i]=269.+.16*(i-22);
            L[i]=min(H[i]-.1,max({260.-2.9*i,limit.low[i]-.1,need}));
            if(i==22)continue;
            for(int j=0;j<65;j++){
                g0[i][j]=(L[i-1]+gain[j]-L[i])/(H[i]-L[i]);
                g1[i][j]=(H[i-1]+gain[j]-L[i])/(H[i]-L[i]);
            }
        }
    }
    using Result=array<double,M>;
    Result score(Price c,int tf,int tl){
        auto [tx,tz,bx,bz,sx,nz,dd]=c;
        tx=max(tx,bx);nz=clamp(nz,0.,1.);
        double dx=sx+dd;
        bool sides=(h.n>=23&&h.n<=25&&h.lo>=-1007&&h.hi<=774)||(h.n==26&&h.p<=131&&h.lo>=-1668&&h.hi<=-1083);
        if(!sides)dx=sx;
        double need=sx*6385+nz*5770-117.001*hypot(sx,nz)+(1-nz)*h.dz;
        need+=(bx-dx)*(bx>=dx?(sides?5895:5845):(sides?6819:6870))+(bz-nz)*(bz>=nz?h.lo:h.hi);
        need+=(dx-sx)*(dx>=sx?(sides?5895:5845):(sides?6819:6870));
        need+=(tx-bx)*5845-(tz-bz)*1824;
        need-=tx*(tx>0?4588:4570)-tz*(tz>0?3251:3262);
        auto late=[](double x,double z){return z>0?abs(x)+.029*z:hypot(x,z);};
        double pay=max({hypot(tx,tz),late(bx,bz),late(tx,bz)});
        double wall=max({hypot(tx,tz),hypot(bx,bz),hypot(tx,bz),hypot(sx,1.),hypot(dx,1.)});
        if(portal&&tf>=112&&tl<=116&&tx>=0&&bz>=0){
            // Price W just BEFORE the crossing probes. Z is measured
            // after the crossing or on the preceding quarter as above.
            // See t11_portal.cpp and t11-window.md for the wall cases.
            double diag=tx*.86684+abs(tz)*.49860;
            double post=late(bx,bz);
            double early=(43*abs(tz)+73*max(hypot(tx,tz),post))/116;
            pay=max({abs(tz),diag,post,early});
            pay+=.00001*wall;
        }
        need-=2*wall+.00001;
        auto *out=&desk.p,*next=&desk.q;auto& tmp=desk.t;
        int l=C-4-(e-22)*32,u=C+265+(e-22)*32;
        assert(l>=0&&u<N&&r>0&&h.p>=128&&tl<=128&&h.k>=joint&&joint<=10);
        for(int k=l;k<=u;k++){
            double dot=max(0.,sx*W[k]+nz*Z[k]);
            double side=abs(sx*Z[k]-nz*W[k])*10.001;
            double extra=0;
            for(int j=1;j<=r;j++){
                double a=1.5*j*dot;
                extra+=min(side,1.000002*hypot(a,side)-a)+dot*(.16*j);
            }
            next->a[1][k]=r*dot*L[e]+extra;
            next->b[1][k]=r*dot*H[e]+extra;
        }
        Result ans;ans.fill(-INF);
        for(int i=e;i>=22;i--){
            int start=i*4-3,end=i==b?h.p:i*4;
            double len=.25*(end-start+1);
            for(int s=1;s>=0;s--){
                if(s?(end<tf):(start>tl))continue;
                bool keep=s||end<tl,cross=!s&&end>=tf;
                assert(keep||cross);
                double x=s?(i<=b?bx:i<=b+joint?dx:sx):tx;
                double z=s?(i<=b?bz:1.):tz;
                for(int j=l;j<=u;j++){
                    double raw=W[j]*x+Z[j]*z;
                    double v0=keep?next->a[s][j]+len*raw*L[i]:-INF;
                    double v1=keep?next->b[s][j]+len*raw*(raw>=0?H[i]:L[i]):-INF;
                    if(cross){
                        double aft=W[j]*bx+Z[j]*bz;
                        double time=raw>=aft?min(end,tl):max(start,tf);
                        double comb=.25*(raw-aft)*(time-start+1)+len*aft+
                            (tz<bz?.25*(bz-tz)*Z[j]:0.);
                        v0=max(v0,next->a[1][j]+comb*L[i]);
                        v1=max(v1,next->b[1][j]+comb*(comb>=0?H[i]:L[i]));
                    }
                    tmp.a[s][j]=v0;tmp.b[s][j]=v1;
                }
                if(!s&&i<=25){
                    for(int m=max(first,start-1);m<=min(last,end-1);m++){
                        auto& best=ans[m-first];
                        for(auto pt:precursors[m-first]){
                            int j=pt.j;
                            assert(j>=l&&j<=u&&pt.speed<=H[i]);
                            if(pt.speed<L[i])continue;
                            double raw=W[j]*x+Z[j]*z;
                            double travel=.25*(end-m)*raw;
                            double lo=next->a[0][j]+travel*L[i];
                            double hi=next->b[0][j]+travel*(travel>=0?H[i]:L[i]);
                            double v=lo+(hi-lo)*(pt.speed-L[i])/(H[i]-L[i]);
                            best=max(best,(v+pt.remain*pay-need)/wall);
                        }
                    }
                }
                if(i==22)continue;
                int left=l+32,right=u-32;
                auto *a=out->a[s],*z1=out->b[s];
                fill(a+left,a+right+1,-INF);
                fill(z1+left,z1+right+1,-INF);
                for(int d=-32;d<=32;d++){
                    double p=g0[i][d+32],q=g1[i][d+32];
                    #pragma omp simd
                    for(int j=left;j<=right;j++){
                        double v0=tmp.a[s][j+d],v1=tmp.b[s][j+d];
                        a[j]=max(a[j],v0+p*(v1-v0));
                        z1[j]=max(z1[j],v0+q*(v1-v0));
                    }
                }
            }
            swap(out,next);l+=32;u-=32;
        }
        return ans;
    }
};
const Price ref[]={
    {2.70,.64,-.59,.38,-.21,.37,-.35},
    {1.89,.35,-.17,.98,-.17,.99,0},
    {2.48,1.29,-.285,.16454,-.037,.014,-.25},
    {1.24,-.245,.001,3.198,.001,.001,0},
    {4.18,.97,-.01,5.76,-.01,0,0},
    {1.15,1.012,-.349,-2.24,-.149,1,-.199},
    {.3914,.47224,-.2885,-2.6715,-.1133,.4485,-.175},
    {5.0,4.37,-.112,-.075,-.11,.827,0},
    {1.43,.14,-.114,1.845,-.114,1,0},
    {19.33316, -14.83812, -0.0948611, 96.49178, -0.09437376, 1, -0.0009629744},
    {1.24, -0.245, 0.001, 3.198, 0.001, 0.001, 0},
    {10.62909, 7.000529, -1.074285, 0.9975731, -0.1410264, 0.9968741, -0.9327343},
    {1.571206, -0.158242, -0.1424539, 1.00009, -0.142478, 0.999929, -1.797741e-05},
    {1.549244, 0.1610183, -0.119737, 1.246619, -0.1256007, 0.9936455, -0.004689054},
    {0.3405866, -0.8560639, -0.08583031, 1.442166, -0.08925376, 0.9724926, -0.003457629},
    {0.3291076, -0.9624588, -0.2350148, -0.2925538, -0.2354074, 0.886858, 0.01996347},
    {1.43, 0.14, -0.114, 1.845, -0.114, 1, 0},
    {0.4262622, -1.049177, -0.2442117, -0.270126, -0.2541171, 0.8440621, -0.003275641},
    {4.18, 0.97, -0.01, 5.76, -0.01, 0, 0},
    {0.9750727, -0.379085, -0.1016278, 0.3344794, -0.1674953, 0.8921747, 0.05498591},
    {1.728777, 0.3989679, -0.1319931, 1.561921, -0.1318816, 0.9995457, -0.0001100402},
    {0.5474706, -1.051836, -0.1169438, 1.594877, -0.154167, 0.9752566, 0.006183283},
    {4.793499, 1.822343, -0.0386794, 4.914798, -0.02056078, 0, -0.01808753},
    {1.477904, -0.02490554, -0.1559674, 0.9923482, -0.1559425, 0.9978873, -2.562529e-05},
    {1.563352, -0.08334719, -0.1530812, 1.061155, -0.1527837, 0.9870876, 0.0002061065},
};
using Result=Test::Result;
void run(const char* file){
    auto raw=timings(269.957,25.55,-2398.25,-2394.03);
    assert(raw.size()==102);
    vector<Timing> checks;
    vector<array<unsigned,M>> live;
    double turn=(13440.-7920-1.01*28)/512;
    double top=269.871+.16*33-.75*turn*turn/28;
    printf("Precursor 98 or later, upper speed through movement 33 %.8f\n",top);
    assert(top<272.2);
    ifstream in(file);string line;
    while(getline(in,line)&&line.rfind("p n k W82",0)){};
    for(auto h:raw){
        int p,n,k;double d;assert(in>>p>>n>>k&&p==h.p&&n==h.n&&k==h.k);
        array<unsigned,M> mask{};
        bool open=false;
        for(int j=0;j<7;j++){
            assert(in>>d);
            if(j>=2&&d<998){
                open=true;
                for(int m=(j<=5?83+j:92);m<=(j<=4?83+j:j==5?91:97);m++)mask[m-first]=15;
                // Later precursors in B92 cannot cover the straight distance
                // to the rebound even without accounting for the bend.
                if(j==6){
                    assert(h.p>=130&&h.p<=131&&h.n==26&&h.lo>=-1668&&h.hi<=-1083);
                    assert(hypot(5895-4588,3251+h.lo)>(h.p-98)*.25*272.2+118);
                }
            }
        }
        assert(in>>line);
        if(portal){
            mask.fill(0);
            open=h.p>=132&&h.p<=134&&h.n==25&&h.k>=14&&h.k<=(h.p==132?19:18);
            if(open){mask[0]=15;if(h.p==133)mask[1]=15;}
        }
        if(open){
            if(!portal)for(int j=0;j<3;j++)mask[j]&=stoi(line.substr(j,1),nullptr,16);
            live.push_back(mask);h.dz+=1.9*4825./456;checks.push_back(h);
        }
    }
    vector<Result> output(checks.size());
    #pragma omp parallel num_threads(3)
    {
      Desk desk;
      #pragma omp for schedule(dynamic)
      for(int i=0;i<(int)checks.size();i++){
        Test t(checks[i],desk);
        output[i].fill(-INF);
        for(int k=104;k<=128;){
            int l=min(k,128);
            unsigned bit=k<=111?1:k<=113?2:k<=115?4:8;
            if(none_of(live[i].begin(),live[i].end(),[&](unsigned b){return b&bit;})){k=l+1;continue;}
            Result best;best.fill(INF);
            for(auto c:ref){
                auto v=t.score(c,k,l);
                for(int j=0;j<M;j++)best[j]=min(best[j],v[j]);
                if(*max_element(best.begin(),best.end())<-.001)break;
            }
            for(int j=0;j<M;j++)if(live[i][j]&bit)output[i][j]=max(output[i][j],best[j]);
            k=l+1;
        }
      }
    }
    int opened[M]{},cnt=portal?2:M;
    printf("Clock and maximum signed margin per precursor. -- means closed earlier.\n");
    for(int i=0;i<(int)checks.size();i++){
        auto h=checks[i];printf("%d %2d %2d [%8.2f,%8.2f] %7.1f ",h.p,h.n,h.k,h.lo,h.hi,h.dz);
        for(int j=0;j<cnt;j++){
            double v=output[i][j];
            if(live[i][j])printf(" %8.3f",max(-999.,v));else printf("       --");
            if(v>=-.001)opened[j]++;
        }
        puts("");
    }
    for(int j=0;j<cnt;j++)printf("Precursor %d open %d/%d\n",first+j,opened[j],portal?(j?5:16):102);
}
}
int main(int argc,char**argv){
    if(argc==5&&string(argv[4])=="portal")window::portal=true;
    else assert(argc==4);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();lip::start=middle::cell(284);
    window::setup(argv[2]);window::run(argv[3]);
}
