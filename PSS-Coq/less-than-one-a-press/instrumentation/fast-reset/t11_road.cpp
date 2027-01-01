// Necessary displacement across all turns from the 1033 patch.
// See RailLip and RailRoad for the geometry and travel inequalities.
#define T11_TRADE_LIBRARY
#include "t11_trade.cpp"

namespace road {
using namespace flight;
struct Timing {int p,n,k;double lo,hi,dz;};
struct V {
    double x=0,z=0;
    double norm()const{return hypot(x,z)*1.000002;}
    V operator+(V v)const{return {x+v.x,z+v.z};}
    V operator*(double t)const{return {x*t,z*t};}
};
struct Test {
    // W (−X) at 30,31 and rebound. Z at rebound. W,Z displacement
    // in the last n movements. Mandatory extra Z before the FF check.
    double w30,w31,wb,zb,wn,zn,g,cx=0,cz=0;
};
// For two adjacent updates separated by j bins, charge not only the
// minimum possible turn, but also a price per signed residual within
// the 16 yaw values per bin. The residuals telescope across updates.
constexpr double rate=.002;
double cost[67];
struct Table {
    double w[4096],z[4096];
    void init(){
        for(int j=0;j<4096;++j){w[j]=-sn(16*j);z[j]=cs(16*j);}
        for(int j=-33;j<=33;j++){
            cost[33+j]=100;
            for(int d=-15;d<=15;d++){
                // j is the *predecessor* bin minus this bin.
                int turn=abs(-16*j+d);
                if(turn>513)continue;
                long long m=max(0LL,100LL*turn-101);
                long long room=1000001LL*51200*51200-1000000LL*m*m;
                int h=0;
                while(4LL*h*h*51200*51200<9*room)++h;
                assert(h<=1501);
                cost[33+j]=min(cost[33+j],(1507-h)/1000.-rate*d);
            }
        }
    }
} T;
vector<Timing> timings(double cap,double snap,double yl=-2406,double yh=-2385){
    vector<Timing> a;
    for(int n=0;n<=26;n++)for(int p=127;p<=156;p++){
        double rise=39.5*n-2*n*n;
        double low=max({-4490.,yl+741-18.75*p-.5,-4424.5-rise});
        double high=min({-4034.,yh+741-18.75*p+(p>=129?snap:max(31.1,snap)),-4369.5-rise});
        if(low>high)continue;
        double lo=3047-(high+4490)*4825./456-1.001,hi=3047-(low+4490)*4825./456+1.001;
        if(snap<80&&p>=129){
            // t11_snap.cpp uses real-valued Z bounds. hi is a bound
            // on that very coordinate, with the conversion pad included.
            static const double caps[]={14.309,14.593,14.971,15.254,15.538,15.727,16.010,16.199,16.389,
                16.578,16.767,16.956,17.145,17.334,17.428,17.617,17.712,17.900,18.090,18.184,18.279,
                18.374,18.467,18.562,18.657,18.751,18.846};
            for(int j=0;j<27;j++)if(hi<=-1600+j*100)
                high=min(high,yh+741-18.75*p+caps[j]+.01);
            if(low>high)continue;
            lo=3047-(high+4490)*4825./456-1.001;
        }
        int b=(p+3)/4;
        for(int k=0;k<n;k++){
            double rise=39.5*k-2*k*k;
            // Live floor at the freefall trigger. No correction after bounce.
            if(high+rise+4587+2<500)continue;
            double dz=((498-rise)*4825.-2905)/456-2.001;
            if(dz>k*(cap+1.5+.16*b+.08*(k+1))+1)continue;
            // Bound positive Z in freefall by the velocity norm.
            // The sideways term is at most 10.001, so the hypotenuse
            // costs <0.26 beyond the speed cap above with cap >= 220.
            if(5653-hi>n*(cap+1.5+.16*b+.08*(n+1))+.26*(n-k)+1)continue;
            // Even braking on every FF movement, positive displacement
            // after the gate is bounded below separately in later checks.
            assert(k>0);
            a.push_back({p,n,k,lo,hi,dz});
        }
    }
    return a;
}
struct Engine {
    Timing h;
    int b,end,last;
    double low[68]{};
    Engine(Timing r):h(r),b((r.p+3)/4),end(b+r.k),last(b+r.n){
        assert(last<68);
        for(int i=1;i<=last;i++){
            // v_j <= v_i + .16*(j-i) for j>=i and <= v_i+2.86*(i-j)
            // for j<i. Include the entire mandatory gate displacement.
            double extra=0;
            for(int j=b+1;j<=end;j++)extra+=j<i?2.86*(i-j):.16*(j-i);
            low[i]=max(220-2.86*i,min(300.,(h.dz-1-extra)/h.k));assert(low[i]>36);
        }
    }
    double lower(Test u,bool cheap=false){
        assert(u.w30>=0&&u.w31>=0&&u.wb>=0&&u.zn>=0&&u.g>=0);
        // Retain launch and rebound Z in both measurements.
        // Split at the first post-quarter point with Z >= -3300.
        // The body just before update 32 has Z>=-2481 by RailRoad,
        // even subtracting 116 from this gives an earlier crossing.
        assert(u.zb>=0&&u.zb+u.cz>=0&&u.w30+u.w31+u.wb+u.cx>=0);
        double need=u.w30*(420+5685)+u.w31*(420+5822)+u.wb*420+u.zb*5695;
        if(u.cx>=0&&u.cz<=0)
            need+=min((420+4895)*u.cx+(5695-3229)*u.cz,
                      (420+5000)*u.cx+(5695-3112)*u.cz);
        else {
            assert(u.cx<=0&&u.cz>=0);
            need+=(420+4594)*u.cx+(5695-3300)*u.cz;
        }
        // Account for the full outer pickup square, the entire width
        // of the road, and the interval of possible rebound heights.
        need+=u.wn*(u.wn>=0?6268:6502)+u.zn*5653+u.g*h.dz;
        need+=(u.wb-u.wn)*(u.wb>=u.wn?5845:6870);
        need+=(u.zb-u.zn)*(u.zb>=u.zn?h.lo:h.hi);
        V vec[68],early[68];
        double a[68],left[69],weight=0,added=0,wmax=0,amax=0;
        for(int i=last;i>=1;i--){
            V w=i<=b?V{u.wb+(i<=31?u.w31:0)+(i<=30?u.w30:0),u.zb}:V{u.wn,u.zn+(i<=end?u.g:0)};
            V e=i<=31?w+V{u.cx,u.cz}:w;
            if(i<=(u.cx>0?20:8))w=e;
            if(i<=b)wmax=max({wmax,w.norm(),e.norm()});
            amax=max({amax,w.norm(),e.norm()});
            vec[i]=w*(i==b?.25*(h.p-4*(b-1)):1.);
            early[i]=e*(i==b?.25*(h.p-4*(b-1)):1.);
            a[i]=max(vec[i].norm(),early[i].norm());weight+=a[i];left[i]=weight;
            added+=a[i]*(.16*i);
        }
        // 116 units of cumulative wall correction, two extra units for
        // component rounding and binary32 position accumulation.
        need-=wmax*116+2*amax;
        if(cheap)return (need-added-10.001*a[last]*(last-end))/weight;
        alignas(64) double D[4096+66],before[4096+66],tmp[4096],other[4096];
        fill_n(D,4096+66,1e12);
        for(int k=0;k<4096;k++)
            if(s16(16*k)<=-13863+512&&s16(16*k)+15>=-13863-512)D[k+33]=0;
        const int q0=u.cx>0?21:9;
        for(int i=1;i<=last;i++){
            if(i<=end){
                auto least=[&](double* row,double* next){
                    for(int j=0;j<33;j++){row[j]=row[j+4096];row[j+4096+33]=row[j+33];}
                    fill_n(next,4096,1e12);
                    for(int j=-33;j<=33;j++){
                        double loss=left[i]*cost[33+j];
                        #pragma omp simd
                        for(int k=0;k<4096;k++)next[k]=min(next[k],row[k+33+j]+loss);
                    }
                };
                bool fork=(u.cx||u.cz)&&q0<=i&&i<=31;
                if(fork&&i==q0)copy_n(D,4096+66,before);
                least(D,tmp);
                if(fork)least(before,other);
                for(int k=0;k<4096;k++){
                    double c=vec[i].x*T.w[k]+vec[i].z*T.z[k];
                    D[33+k]=tmp[k]+low[i]*(a[i]-c);
                    if(fork){
                        // Cross once in this movement or carry both
                        // histories. A partial crossing quarter has a
                        // coefficient between the two full endpoints.
                        double u0=early[i].x*T.w[k]+early[i].z*T.z[k];
                        before[33+k]=other[k]+low[i]*(a[i]-u0);
                        D[33+k]=min(D[33+k],before[33+k]);
                    }
                }
            }else{
                // Freefall fixes heading, but allows lateral velocity.
                for(int k=0;k<4096;k++){
                    double c=vec[i].x*T.w[k]+vec[i].z*T.z[k];
                    double side=10.001*abs(vec[i].x*T.z[k]-vec[i].z*T.w[k]);
                    D[33+k]+=low[i]*(a[i]-c)-side;
                }
            }
        }
        // Remaining weights never increase. Sum_i left[i]*(r_i-r_{i-1})
        // is at least -15*left[1] for within-bin residues r_i in [0,15].
        return (need-added+*min_element(D+33,D+4129))/weight-15*rate;
    }
};
// Search only for stronger inequality coefficients. Every evaluated
// support is valid independently. An unsuccessful search cannot exclude.
using Point=array<double,8>;
Test trial(Point p,int side){
    for(int j:{0,1,2,3,6,7})p[j]=abs(p[j]);
    double dx=side?p[6]:-min(p[6],.999999*(p[0]+p[1]+p[2]));
    double dz=side?-min(p[7],p[3]):p[7];
    double z=clamp(p[5],0.,1.);
    return {p[0],p[1],p[2],p[3],p[4],z,1-z,dx,dz};
}
struct Search{
    Engine e;
    struct Vertex{double result;Point p;};
    Vertex tune(int side,int iter){
        array<Vertex,9> v;
        auto check=[&](Point p){return Vertex{e.lower(trial(p,side)),p};};
        Point start=side?Point{.04,.03,.02,.13,.02,.18,.09,.09}:
                         Point{.08,.03,.01,.045,.0,.11,.055,.05};
        const Point scale={.05,.04,.03,.06,.04,.22,.05,.05};
        for(int i=0;i<=8;i++){
            auto q=start;if(i<8)q[i]+=scale[i];v[i]=check(q);
        }
        auto cmp=[](const Vertex&a,const Vertex&b){return a.result>b.result;};
        for(int t=0;t<iter;t++){
            sort(v.begin(),v.end(),cmp);
            if(v[0].result>264)break;
            Point center{};
            for(int i=0;i<8;i++)for(int j=0;j<8;j++)center[j]+=v[i].p[j]/8;
            auto tryIt=[&](double r){
                Point q{};for(int j=0;j<8;j++)q[j]=center[j]+r*(center[j]-v[8].p[j]);
                return check(q);
            };
            auto a=tryIt(1);
            if(a.result>v[0].result){auto b=tryIt(1.8);v[8]=cmp(a,b)?a:b;}
            else if(a.result>v[7].result)v[8]=a;
            else{
                auto b=tryIt(-.5);
                v[8]=cmp(a,b)?a:b;
            }
        }
        return *min_element(v.begin(),v.end(),cmp);
    }
};
void run(double snap,int steps){
    T.init();
    auto a=timings(270.25,snap);
    vector<Test> list;
    for(double x:{.04,.08,.15})for(double r:{.50,.8}){
        list.push_back({0,x,0,x*r,0,0,1});
        list.push_back({x,0,0,x*r,0,0,1});
        list.push_back({0,x,0,x*r,.02,.50,.50});
    }
    list.push_back({0,.05,0,.06,.05,1,0});
    list.push_back({.64,.1,0,.68,.05,.2,0});
    list.push_back({.04268,.09310,.00888,.04297,-.01107,.84240,.15760});
    list.push_back({.10011,.07526,.00022,.06739,-.00887,.06177,.93823});
    list.push_back({.07679,.10405,.02351,.06791,-.00531,.07135,.92865});
    list.push_back({.09037,.12127,.00007,.07362,.00051,0,1});
    int Base=list.size();
    for(double x:{.04,.08,.15,.30})for(double y:{.35,.70,1.}){
        list.push_back({x*.25,0,0,x,.02,.2,.8,x*y,-x*y});
        list.push_back({x*.25,0,0,x,.02,.04,.96,x*y,-x*y});
        list.push_back({x*.35,0,0,x,.02,.75,.25,x*y,-x*y});
    }
    int East=list.size();
    for(double x:{.04,.08,.15,.30})for(double y:{.4,.7,.99}){
        list.push_back({x,0,0,x*.1,.02,.2,.8,-x*y,x*y});
        list.push_back({x,0,0,x*.1,.02,.04,.96,-x*y,x*y});
        list.push_back({x,0,0,x*.2,.02,.75,.25,-x*y,x*y});
    }
    printf("timings %zu base %d east %d\n",a.size(),Base,East);fflush(stdout);
    vector<double> result(a.size(),0);
    vector<int> best(a.size(),0);
    vector<double> west(a.size(),0),east(a.size(),0);
    #pragma omp parallel for schedule(dynamic) num_threads(4)
    for(int i=0;i<int(a.size());i++){
        Engine e(a[i]);
        for(bool cheap:{true,false})
        for(int j=0;j<int(list.size());j++){
            double r=e.lower(list[j],cheap);
            if(r>result[i]){result[i]=r;best[i]=j;}
            if(result[i]>266.)break;
            if(j+1==Base)break;
        }
        west[i]=east[i]=result[i];
        for(int j=Base;j<int(list.size());j++){
            double &d=j<East?west[i]:east[i];
            if(d>262.)continue;
            double r=e.lower(list[j]);d=max(d,r);
        }
        Search tune{e};
        if(steps>0&&east[i]<261){
            auto v=tune.tune(0,steps);east[i]=max(east[i],v.result);
            if(west[i]<261)west[i]=max(west[i],tune.tune(1,steps).result);
            if(east[i]<260){
                auto w=trial(v.p,0);
                #pragma omp critical
                {printf("test %d %d %d %.5f {%.5f,%.5f,%.5f,%.5f,%.5f,%.5f,%.5f,%.5f,%.5f}\n",
                  a[i].p,a[i].n,a[i].k,v.result,w.w30,w.w31,w.wb,w.zb,w.wn,w.zn,w.g,w.cx,w.cz);fflush(stdout);}
            }
        }
        result[i]=min(west[i],east[i]);
    }
    vector<int> seq(a.size());iota(seq.begin(),seq.end(),0);
    sort(seq.begin(),seq.end(),[&](int i,int j){return result[i]<result[j];});
    printf("snap %.3f timings %zu\n",snap,seq.size());
    trade::bound((floor(result[seq[0]]*1e5)-1)*1e-5,270.25f);
    for(int i:seq){
        auto r=a[i];
        printf("launch %.9f p %d n %d k %d z %.2f..%.2f west %.3f east %.3f\n",
            result[i],r.p,r.n,r.k,r.lo,r.hi,west[i],east[i]);
    }
}
}
#ifndef T11_ROAD_LIBRARY
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    if(argc==2)road::run(80.,0);
    road::run(25.55,argc>2?stoi(argv[2]):0);
}
#endif
