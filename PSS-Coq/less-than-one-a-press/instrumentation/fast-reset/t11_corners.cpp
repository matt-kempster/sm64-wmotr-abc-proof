// A necessary travel test for the positive turns on the small 1033 patch.
// Keep both intermediate crossings, the live road, and the final flight in
// the same weighted projection. See docs/t11-corners.md.
#define T11_ROAD_LIBRARY
#include "t11_road.cpp"

namespace corner {
using namespace road;
using P=array<double,10>;
struct Gate {
    int first,last;
    V weight;
    double rhs;
};
constexpr int minYaw=-13848,maxYaw=-13421;
constexpr double X=427.59,Z=5704.06;
constexpr double gain=.16;
struct Workspace{
    // An unwrapped range of bins. 33 per movement in each direction.
    static constexpr int N=4800,center=2400;
    double d[3][N],tmp[3][N],w[N],z[N];
    Workspace(){
        for(int k=0;k<N;k++){
            w[k]=-sn(16*(k-center)-13824);
            z[k]=cs(16*(k-center)-13824);
        }
    }
};
struct Problem:Engine{
    bool pillarWest;
    Workspace& mem;
    Problem(Timing h,int side,Workspace& m):Engine(h),
           pillarWest(side&1),mem(m){
        for(int i=1;i<=last;i++)low[i]=max(low[i],256.19863-2.86*i);
    }
    double lower(P x,bool cheap=false){
        for(int i:{0,1,2,3,6,7,8,9})x[i]=abs(x[i]);
        auto [w30,w31,wb,zb,wn,zn,pw,pz,tw,tz]=x;
        zn=clamp(zn,0.,1.);
        double g=1-zn;
        // The first crossing of Z >= -3300 is followed by the last
        // crossing of Z >= -1824. At most 70 per quarter plus a single
        // 118 allowance. See t11_pillar, t11_tunnel, t11_elbow and RailRoad.
        Gate p=pillarWest?Gate{82,109,{pw,-pz},
            min((X+4895)*pw-(Z-3229)*pz,(X+5000)*pw-(Z-3112)*pz)}:
            Gate{33,107,{-pw,pz},-(X+4594)*pw+(Z-3300)*pz};
        Gate t=Gate{104,128,{tw,-tz},
            min({(X+5845)*tw-(Z-1773)*tz,(X+5895)*tw-(Z-1749)*tz,
                 (X+5916)*tw-(Z-1636)*tz})};
        // For an impact in movement 32 the crossing is no later than
        // the impact itself, since the entire target is beyond it.
        assert(h.lo> -1824);
        t.last=min(t.last,h.p);
        // When its coefficient is zero, allow either side of a gate.
        if(pw==0&&pz==0)p={1,109,{},0};
        if(tw==0&&tz==0)t={1,min(128,h.p),{},0};
        double need=(X+5685)*w30+(X+5822)*w31+X*wb+Z*zb+p.rhs+t.rhs;
        need+=min(0.,w30+w31+wb+p.weight.x+t.weight.x)*(445.24-X);
        need+=min(0.,zb+p.weight.z+t.weight.z)*(5712.98-Z);
        // Include the whole 117-radius disk at the box.
        need+=wn*6385+zn*5770-117.001*hypot(wn,zn)+g*h.dz;
        need+=(wb-wn)*(wb>=wn?5845:6870);
        need+=(zb-zn)*(zb>=zn?h.lo:h.hi);
        V v[68][3];
        double a[68]{},left[68],added=0,weight=0,wall=0,amax=0;
        bool possible[68][3]{};
        for(int i=last;i>=1;i--){
            V u=i<=b?V{wb+(i<=30?w30:0)+(i<=31?w31:0),zb}:V{wn,zn+(i<=end?g:0)};
            int q1=4*i-3,q2=i==b?h.p:4*i;
            double len=.25*(q2-q1+1);
            for(int s=0;s<3;s++){
                if(!s&&q1>p.last)continue;
                if(s==1&&(q2<p.first||q1>t.last))continue;
                if(s==2&&q2<t.first)continue;
                possible[i][s]=true;
                V r=u;
                if(s<=1)r=r+t.weight;
                if(s==0)r=r+p.weight;
                v[i][s]=r*len;
                if(i<=b)wall=max(wall,r.norm());
                amax=max(amax,r.norm());
                a[i]=max(a[i],v[i][s].norm());
            }
            weight+=a[i];left[i]=weight;added+=a[i]*(gain*i);
        }
        need-=116*wall+2*amax;
        if(cheap)return (need-added-10.001*a[last]*(last-end))/weight;
        // Each stage can continue, or spend this update crossing.
        // A crossing quarter within a movement gives a convex
        // combination of its two endpoint coefficients.
        auto& [D,tmp,W,F]=mem;
        constexpr double inf=1e8;
        for(auto& row:D)fill_n(row,Workspace::N,inf);
        int l=Workspace::center+((minYaw+13824)>>4),r=Workspace::center+((maxYaw+13824)>>4);
        fill(D[0]+l,D[0]+r+1,0.);
        bool active[3]={true,false,false};
        Gate gate[2]={p,t};
        for(int i=1;i<=end;i++){
            l-=33;r+=33;assert(l>=33&&r+33<Workspace::N);
            for(int s=0;s<3;s++)if(active[s]){
                fill(tmp[s]+l,tmp[s]+r+1,inf);
                for(int j=-33;j<=33;j++){
                    double dc=left[i]*cost[j+33];
                    #pragma omp simd
                    for(int k=l;k<=r;k++)tmp[s][k]=min(tmp[s][k],D[s][k+j]+dc);
                }
            }
            bool next[3]{};
            int q1=4*i-3,q2=i==b?h.p:4*i;
            for(int s=0;s<3;s++){
                bool keep=active[s]&&(s==2||q2<gate[s].last);
                bool cross=s&&active[s-1]&&q2>=gate[s-1].first&&q1<=gate[s-1].last;
                if(!keep&&!cross)continue;
                next[s]=true;
                assert(possible[i][s]&&(!cross||possible[i][s-1]));
                V b=v[i][s],e=cross?v[i][s-1]:b;
                #pragma omp simd
                for(int k=l;k<=r;k++){
                    double c=b.x*W[k]+b.z*F[k];
                    double old=e.x*W[k]+e.z*F[k];
                    double stay=keep?tmp[s][k]+low[i]*(a[i]-c):inf;
                    double change=cross?tmp[s-1][k]+low[i]*(a[i]-max(c,old)):inf;
                    D[s][k]=min(stay,change);
                }
            }
            copy_n(next,3,active);
        }
        assert(active[2]);
        for(int i=end+1;i<=last;i++){
            V w=v[i][2];
            for(int k=l;k<=r;k++){
                double c=w.x*W[k]+w.z*F[k];
                double side=10.001*abs(w.x*F[k]-w.z*W[k]);
                double t=1.5*left[i];
                // Each lateral choice costs forward speed. The linear
                // support of the unit stick disk covers every magnitude.
                double cap=1.000002*sqrt(t*t+side*side)-t;
                D[2][k]+=low[i]*(a[i]-c)-min(side,cap);
            }
        }
        return (need-added+*min_element(D[2]+l,D[2]+r+1))/weight-15*rate;
    }
};
void run(){
    T.init();
    for(int k=0;k<4096;k++)assert(hypot(T.w[k],T.z[k])<1.000002);
    auto a=timings(269.957,25.55,-2398.25,-2394.03);
    for(auto& r:a){
        // Replace RailRoad's loose two-unit tolerance on the
        // difference between projected floor heights by 0.1.
        r.dz+=1.9*4825./456;
    }
    vector<P> tests={
        {0,0,0,.342207,-.019048,.342207,0,0,.326309,.204950},
        {0,0,0,1,-.027285,1,.800661,.752146,.125546,.066039},
        {0,0,0,.366665,0,0,0,0,.332299,.20605},
        {0,0,0,.35,0,0,0,0,.318,.203},
        {0,0,0,.46,0,0,.405,.388,.05,.03},
        {.014,.005,.105,1.29,-.005,0,.917,.927,.162,.103},
        {0,0,0,.45,0,.45,.40,.39,.05,.03},
        {0,0,0,.32,-.0035,.32,0,0,.30,.194},
        {0,0,.02,1,-.026,1,.767,.75,.15,.045},
        {.055,.006,.044,1,-.086,.95,.862,.782,.082,.045},
        {0,0,0,1,-.04,1,0,0,.92,.6},
        {0,0,0,.6,-.01,.60,0,0,.56,.34},
        {0,0,0,.75,-.10,.75,0,0,.7,.40},
        {0,0,0,.2,0,.20,0,0,.19,.13},
        {0,0,0,.290611,-.004265,.290667,0,0,.266410,.162512},
        {0,0,0,.287189,-.000639,.287430,.292164,.278915,.010732,.005532},
        {0,0,0,.030368,.000726,.028371,0,0,.073671,.042117},
        {0,.065616,0,.251487,-.006695,.251456,0,0,.195034,.122867}
    };
    for(double w:{.06,.13,.22})for(double z:{0.,.4,1.}){
        tests.push_back({w*.4,w*.5,w*.1,w*.63,0,z,0,0,0,0});
        tests.push_back({0,0,w,w*.66,0,z,0,0,0,0});
        tests.push_back({w*.25,0,0,w,.02,z,w,-w,0,0});
        tests.push_back({w*.75,w*.25,0,w*.1,.02,z,w*.75,w*.75,0,0});
        tests.push_back({w,.01,0,w,.008,z,w*.7,w*.7,w,w});
        tests.push_back({w,0,.01,w*.35,.02,z,w*.6,w*.8,w*.8,w});
        tests.push_back({w,0,.01,w,.01,z,w*.4,w*.4,w*.4,w*.4});
    }
    vector<array<double,4>> result(a.size());
    printf("timings %zu tests %zu\n",a.size(),tests.size());fflush(stdout);
    #pragma omp parallel num_threads(3)
    {
        Workspace m;
        #pragma omp for schedule(dynamic)
        for(int i=0;i<int(a.size());i++){
            for(int s=2;s<4;s++){
                auto& d=result[i][s];Problem e(a[i],s,m);
                d=256.19863;
                for(bool cheap:{true,false}){
                    for(auto x:tests){
                        if(d>270)break;
                        double v=e.lower(x,cheap);
                        d=max(d,v);
                    }
                }
            }
        }
    }
    array<double,4> least{500,500,500,500};
    for(int i=0;i<int(a.size());i++){
        auto r=a[i];
        printf("%d %d %d",r.p,r.n,r.k);
        for(int s=2;s<4;s++){
            printf(" %.7f",result[i][s]);
            least[s]=min(least[s],result[i][s]);
        }
        puts("");
    }
    printf("minimum EW %.9f WW %.9f\n",least[2],least[3]);
}
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    corner::run();
}
