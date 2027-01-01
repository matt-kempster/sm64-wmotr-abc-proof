// Immediate departure on the same 1033 landing patch as t11_middle.cpp.
// Enclose the ground update before any airborne steering or rebound.
#define T11_MIDDLE_LIBRARY
#include "t11_middle.cpp"
namespace lip {
using namespace patch1033;
B mul(B a,B b){return (a*b.l).join(a*b.h);}
B divide(B a,B b){
    assert(b.l>0);
    return B(a.l/b.l,a.h/b.l).join(B(a.l/b.h,a.h/b.h));
}
B norm(B x,B z){
    auto sq=[](B u){return B(u.l<=0&&0<=u.h?0:min(u.l*u.l,u.h*u.h),max(u.l*u.l,u.h*u.h));};
    B t=sq(x)+sq(z);
    return {sqrtf(t.l),sqrtf(t.h)};
}
struct Dir{int a,b;B s,c;};
map<pair<int,int>,Dir> cache;
Dir dir(int a,int b){
    auto k=pair{a,b};
    if(auto it=cache.find(k);it!=cache.end())return it->second;
    Dir d{a,b,sn(16*a),cs(16*a)};
    for(int i=a+1;i<=b;i++){
        d.s=d.s.join(sn(16*i));d.c=d.c.join(cs(16*i));
    }
    cache.emplace(k,d);return d;
}
M start{};
Position patch(){return {{start.x-1/64.f,start.x+1/64.f},start.y,{start.z-1/32.f,start.z+1/32.f}};}
struct State{
    B speed;
    Dir d;
    B mag;
    pair<B,B> slide()const{
        auto &t=ts[1033];
        B x=speed*sn(start.a),z=speed*cs(start.a),n=norm(x,z);
        B f=d.c;
        if(f.l<0){
            B l=mul({f.l,min(0.f,f.h)},B(.5f)+divide(speed*.5f,100));
            f=f.h<0?l:l.join({0,f.h});
        }
        B loss=B(.98f)+mul(mag,f)*.02f;
        x=x+mul(mul(z,mag),d.s)*.05f;
        z=z-mul(mul(x,mag),d.s)*.05f;
        B b=norm(x,z);
        // The game skips renormalization when either rounded norm is zero.
        // A positive new norm is at least sqrt(min positive binary32).
        // Include both branches when the interval straddles zero.
        if(b.h>0&&n.h>0){
            bool maySkip=b.l==0||n.l==0;
            b.l=max(b.l,sqrtf(numeric_limits<float>::denorm_min()));
            B u=divide(mul(x,n),b),v=divide(mul(z,n),b);
            x=maySkip?x.join(u):u;z=maySkip?z.join(v):v;
        }
        float a=10.f*sqrtf(t.x*t.x+t.z*t.z);
        return {mul(x+a*sn(t.ang),loss),mul(z+a*cs(t.ang),loss)};
    }
};
long long nodes=0,closed=0;
bool stays(const State& p){
    auto [vx,vz]=p.slide();
    auto prior=patch();
    B slope=ts[1033].y;
    for(int q=1;q<=4;q++){
        Position u{prior.x+mul(slope,vx*.25f),prior.y,prior.z+mul(slope,vz*.25f)};
        if(u.x.h-u.x.l>32||u.z.h-u.z.l>32||
           !u.probe(30,24,65536,true)||!u.probe(60,50,65536,true))return false;
        B height=0,ny=0;
        bool first=true;
        for(int x=int(u.x.l);x<=int(u.x.h);x++)
        for(int z=int(u.z.l);z<=int(u.z.h);z++){
            float h,g;
            int id=floorAt(x,u.y.l,z,h),id2=floorAt(x,u.y.h,z,g);
            // At fixed X/Z each earlier floor becomes eligible monotonically.
            if(!id||id!=id2||u.y.h>h+100.f)return false;
            height=first?B(h):height.join(h);
            ny=first?B(ts[id].y):ny.join(ts[id].y);first=false;
        }
        assert(!first);
        prior={u.x,height,u.z};slope=ny;
    }
    return true;
}
// Enclose wall-free departures with three ordinary supporting quarters.
// Ignoring a wall or ceiling rejects no member of that class. Any
// uncertain floor choice is subdivided, never taken on faith.
bool narrow=false;
bool covers(const State&p){
    auto [vx,vz]=p.slide();
    const B s=norm(vx,vz);
    if(double(s.h)>double(p.speed.l)+(narrow?0.:1.5)||s.l<220)return false;
    auto prior=patch();
    B slope=ts[1033].y;
    for(int q=1;q<=4;q++){
        Position u{prior.x+mul(slope,vx*.25f),prior.y,prior.z+mul(slope,vz*.25f)};
        if(q==4)return narrow?u.x.l>=435&&u.z.h<=-5700&&u.y.l>=-2400&&u.y.h<=-2390:
                    u.x.l>=420&&u.z.h<=-5695&&u.y.l>=-2406&&u.y.h<=-2385;
        B height=0,ny=0;
        bool first=true;
        for(int x=int(u.x.l);x<=int(u.x.h);x++)
        for(int z=int(u.z.l);z<=int(u.z.h);z++){
            float h,g;
            int id=floorAt(x,u.y.l,z,h),id2=floorAt(x,u.y.h,z,g);
            if(!id||id!=id2)return false;
            height=first?B(h):height.join(h);
            ny=first?B(ts[id].y):ny.join(ts[id].y);first=false;
        }
        assert(!first);
        prior={u.x,height,u.z};slope=ny;
    }
    abort();
}
float record;
State possible{0,{0,0,0,0},0};
bool envelope=false;
void scan(State p){
    if(p.speed.l>=record)return;
    ++nodes;
    if(envelope?covers(p)||(narrow&&stays(p)):stays(p)){closed++;return;}
    auto [u,d,v]=p;
    float r=(u.h-u.l)*3.f;
    float s=.1f*u.h*v.h*min(1.f,(d.b-d.a)*.0016f);
    float m=.08f*u.h*(v.h-v.l);
    float cut=.5f*(u.h+u.l),half=.5f*(v.h+v.l);
    if(r>=max(s,m)&&cut>u.l&&cut<u.h){
        scan({{u.l,cut},d,v});scan({{nextafterf(cut,INFINITY),u.h},d,v});return;
    }
    if(s>=m&&d.a!=d.b){
        int k=(d.a+d.b)/2;
        scan({u,dir(d.a,k),v});scan({u,dir(k+1,d.b),v});return;
    }
    if(v.l<half&&half<v.h){
        scan({u,d,{nextafterf(half,INFINITY),v.h}});scan({u,d,{v.l,half}});return;
    }
    if(u.l<u.h){
        if(cut>=u.h)cut=nextafterf(u.h,-INFINITY);
        scan({{u.l,cut},d,v});scan({{nextafterf(cut,INFINITY),u.h},d,v});return;
    }
    if(v.l<v.h){
        scan({u,d,v.h});scan({u,d,v.l});return;
    }
    record=u.l;possible=p;
}
void run(Dir d,B m){
    nodes=closed=0;record=285;
    scan({{0,285},d,m});
    auto &a=possible;
    printf("first unresolved [%.10f,%.10f] angle %d..%d magnitude [%.9f,%.9f] boxes %lld closed %lld\n",
        record,a.speed.h,16*a.d.a,16*a.d.b,a.mag.l,a.mag.h,nodes,closed);fflush(stdout);
    assert(record<285&&a.speed.l==a.speed.h&&a.d.a==a.d.b&&a.mag.l==a.mag.h);
    M q=start;
    q.s=record;q.x=patch().x.l;q.z=patch().z.h;
    Motion v=slide303(q,16*a.d.a,a.mag.l);
    if(d.a!=d.b)assert(record==246.806182861328125f);
    else if(d.a==176)assert(record==269.65972900390625f);
    else if(d.a==165)assert(record==270.4803466796875f);
    else if(d.a==160)assert(record==270.856964111328125f);
    else if(d.a==162)assert(record==270.706024169921875f);
    else if(d.a==164)assert(record==270.555450439453125f);
    M land;
    printf("v %.10f %.10f %.10f yaw %d\n",v.vx,v.vz,v.s,v.yaw);
    assert(exitAt(q,v,land));printf("exit");land.print();puts("");
    int change=0,request=16*a.d.a;
    int actual=nearest(request,stored,landingCamera,change);
    assert(!change);
    auto pair=pad.at(s16(actual+stored-landingCamera));
    printf("camera %d stored %d stick %d %d direction %d bin changed %d\n",
           landingCamera,stored,pair.first,pair.second,actual,change);
    for(int i=0;i<3;i++){
        q.s=i==0?nextafterf(record,0):i==1?record:284;
        auto vel=slide303(q,request,a.mag.l);
        float x=q.x,z=q.z,y=q.y;
        int f=q.f;
        printf("arrival %.10f",q.s);
        for(int k=1;k<=4;k++){
            x+=ts[f].y*(vel.vx*.25f);z+=ts[f].y*(vel.vz*.25f);
            assert(!wall(x,y+30,z,24,k)&&!wall(x,y+60,z,50,k));
            float h;f=floorAt(x,y,z,h);assert(f);
            printf(" %d (%.9g %.9g)",f,x,z);
            if(y>h+100)break;
            y=h;
        }
        puts("");
    }
    fflush(stdout);
}
void check(){
    envelope=true;record=285;nodes=closed=0;
    scan({{246.806182861328125f,271.25f},dir(0,4095),{0,1}});
    printf("envelope %lld nodes %lld leaves stop %.10f d %d %g\n",nodes,closed,record,possible.d.a*16,possible.mag.l);fflush(stdout);
    assert(record==285);
    narrow=true;nodes=closed=0;
    scan({{246.806182861328125f,256.f},dir(0,4095),{0,1}});
    printf("envelope narrow %lld nodes %lld leaves stop %.10f d %d %g\n",nodes,closed,record,possible.d.a*16,possible.mag.l);fflush(stdout);
    assert(record==285);
}
}
// Linear support of the two displacements on either side of one
// rebound. Use every heading, with the minimum turn charge between
// adjacent 16-unit bins. Launch and pickup positions are enclosures.
namespace necessary {
struct Dir{
    double x,z;
    double w()const{return hypot(x,z)+.000002;}
};
struct Case{int p,n;double e,lo,hi;int k=0;double dz=0;bool fixed=false;};
struct Bound{double total,weight;
    double speed(double walls,double gain=0)const{return (total-walls)/weight-gain;}
};
using Row=array<double,4096>;
struct Ray{
    Dir d;
    double w;
    Row turn,drift;
    Ray(Dir dir):d(dir),w(d.w()){
        for(int k=0;k<4096;++k){
            double s=sn(16*k),c=cs(16*k);
            turn[k]=w-(-d.x*s+d.z*c);assert(turn[k]>0);
            drift[k]=10.001*abs(d.x*c+d.z*s);
        }
    }
};
struct Support{
    Ray a,b,g;
    double gamma;
    Support(Dir u,Dir v,double y=0):a(u),b(v),g({v.x,v.z+y}),gamma(y){
        assert(u.x>=v.x&&u.x>=0&&u.z>=0&&v.z>=0&&y>=0&&max({a.w,b.w,g.w})<=1.6);
    }
    double need(Case r)const{
        // Signed west and positive Z. The same rebound column occurs
        // in both projections. Allow one unit from integer columns.
        double X=r.fixed?-6387:-5844,z=(a.d.z>=b.d.z?r.lo-1:r.hi+1);
        double x0=r.fixed?420:435,z0=r.fixed?-5695:-5700;
        return a.d.x*(x0-X)+a.d.z*(z-z0)
             + b.d.x*(X+(b.d.x>=0?6268:6502))+b.d.z*(5653-z)+gamma*r.dz;
    }
};
// RailAll.enough 1 k h by direct integer comparison.
double debit(int j){
    if(!j)return 0; // allow freefall on a fixed heading
    long long k=16*j-15;
    assert(1<=k&&k<=513);
    long long m=max(0LL,100*k-101);
    long long room=1000001LL*51200*51200-1000000LL*m*m;
    int h=0;
    while(4LL*h*h*51200*51200<9*room)++h;
    assert(h<=1501);
    return (1507-h)*.001;
}
double loss[34];
Bound price(Case r,const Support& f,bool optimize){
    // For each fixed landing quarter and pickup tick, the penalty
    // separates into one cost per heading transition. No speed grid.
    int n=r.n,b=(r.p+3)/4;
    double w=f.a.w*(r.p*.25)+f.g.w*r.k+f.b.w*(n-r.k);
    Row D,V;
    D.fill(1.e30);
    for(int k=0;k<4096;k++)
       if(s16(16*k)<=-13863+512&&s16(16*k)+15>=-13863-512)D[k]=0;
    double add=0,left=w;
    for(int i=1;i<=b+n;i++){
        const Ray&h=i<=b?f.a:i<=b+r.k?f.g:f.b;
        const double t=i==b?(r.p-4*(b-1))*.25:1;
        add+=h.w*t*(.16*i);
        if(optimize){
            double q=220-2.86*i;
            if(r.k){
                // Even allowing a net +116 toward the clearance gate,
                // every speed must support the intervening Z travel.
                // Earlier speeds can be 2.86 larger per elapsed tick.
                double extra=0;
                for(int j=b+1;j<=b+r.k;j++)
                    extra+=j<i?2.86*(i-j):.16*(j-i);
                q=max(q,(r.dz-116-2-extra)/r.k);
                if(q>300)q=300;
            }
            assert(q>36&&left>0);
            // Lower bound on each admissible cumulative penalty.
            // Circular array extension avoids masking in the inner loop.
            double row[4096+66], cost[67];
            for(int j=-33;j<4096+33;j++)row[j+33]=D[j&4095];
            for(int j=0;j<=66;j++)cost[j]=left*loss[abs(j-33)];
            for(int k=0;k<4096;k++){
                double u=1.e30;
                if(!r.k||i<=b+r.k)
                   for(int j=0;j<67;j++)u=min(u,row[k+j]+cost[j]);
                // Only an unchanged heading could have used freefall.
                if(i>b+r.k)u=min(u,D[k]-t*h.drift[k]);
                if(r.fixed&&i==b&&s16(16*k)>-3370)u=1.e30;
                if(r.fixed&&i==b&&s16(16*k)+15<-3400)u=1.e30;
                V[k]=u+t*q*h.turn[k];
            }
            D=V;
        }
        left-=h.w*t;
    }
    // Two units over all movements for binary32 component and
    // coordinate rounding, strictly more than 0.01 per update for
    // the unit-size directions below. No collision credit here.
    double penalty=optimize?*min_element(D.begin(),D.end()):-10.001*(n-r.k)*f.b.w;
    return {f.need(r)+penalty-add-2,w};
}
vector<Case> cases(double e,bool gate){
    vector<Case> ret;
    for(int n=0;n<=26;n++)for(int p=127;p<=156;p++){
        double rise=39.5*n-2*n*n;
        double low=max({-4490.,-2400+741-18.75*p-.5,-4424.5-rise});
        double high=min({-4034.,-2390+741-18.75*p+e,-4369.5-rise});
        if(low>high)continue;
        double lo=3047-(high+4490)*4825./456-.0001,hi=3047-(low+4490)*4825./456+.0001;
        if(!gate){ret.push_back({p,n,e,lo,hi});continue;}
        for(int k=0;k<n;k++){
            double rise=39.5*k-2*k*k;
            // If no live surface can be low enough, Z is unavailable.
            if(high+rise+4587+2<500)continue;
            double dz=((498-rise)*4825.-2905)/456-2.001;
            if(dz>k*284.+118)continue;
            assert(k>0);
            ret.push_back({p,n,e,lo,hi,k,dz});
        }
    }
    return ret;
}
void solve(){
    for(int j=0;j<=33;j++)loss[j]=debit(j);
    vector<Support> s;
    s.emplace_back(Dir{.78,.626},Dir{.07,1});
    s.emplace_back(Dir{.86,.51},Dir{.05,.6});
    s.emplace_back(Dir{.72,.69},Dir{.05,.2});
    s.emplace_back(Dir{.85,.53},Dir{.15,1.5});
    s.emplace_back(Dir{.78,.626},Dir{.13,.74});
    s.emplace_back(Dir{.065,.05},Dir{.05,1});
    for(auto& r:s)assert(max(r.a.w,r.b.w)<1.6);
    vector<Support> g;
    for(double x:{.08,.17,.30,.48}){
        g.emplace_back(Dir{.78*x,.626*x},Dir{0,0},1);
        g.emplace_back(Dir{.85*x,.53*x},Dir{-.14,.35},.65);
        g.emplace_back(Dir{.85*x,.53*x},Dir{-.2,.03},.97);
    }
    g.emplace_back(Dir{.065,.05},Dir{.05,1},0);
    for(bool gate:{true,false})for(double e:{80.,20.}){
        const auto cc=cases(e,gate);
        const auto& family=gate?g:s;
        // Slots 3 and later spend the entire allowance no later than
        // the rebound. They do not alter the clearance travel budget.
        double walls[]={0,34,116,116,275,400};
        vector<array<double,6>> results(cc.size());
        vector<array<int,6>> winners(cc.size());
        #pragma omp parallel for schedule(dynamic) num_threads(4)
        for(int i=0;i<(int)cc.size();i++){
            auto r=cc[i];
            results[i].fill(-1.e9);
            for(bool use:{false,true})
            for(int j=0;j<(int)family.size();j++){
                auto& f=family[j];
                Bound p=price(r,f,use);
                for(int k=0;k<6;k++){
                    double a=p.speed(walls[k]*(k>=3?f.a.w:max(f.a.w,f.g.w)));
                    if(a>results[i][k]){results[i][k]=a;winners[i][k]=j;}
                }
                if(results[i][2]>256&&results[i][5]>256)break;
            }
        }
        for(int k=0;k<6;k++){
            int best=0;
            map<int,pair<double,int>> bins;
            for(int i=0;i<(int)cc.size();i++){
                if(results[i][k]<results[best][k])best=i;
                auto r=cc[i];
                if(!bins.count(r.n)||results[i][k]<bins[r.n].first)
                  bins[r.n]={results[i][k],i};
            }
            auto r=cc[best];
            printf("gate %d e %.1f walls %.1f%s cases %zu min %.8f p %d n %d k %d support %d\n",
             gate,e,walls[k],k>=3?" early":"",cc.size(),results[best][k],r.p,r.n,r.k,winners[best][k]);
            if(gate&&k==2)assert(results[best][k]>246.9);
            if(gate&&k==4)assert(results[best][k]>252.10);
            if(!k)for(auto [n,v]:bins)if(v.first<=256)
                printf(" n %d min %.5f p %d sup %d\n",n,v.first,cc[v.second].p,winners[v.second][k]);
            fflush(stdout);
        }
    }
    double rise=39.5*14-2*14*14;
    Case r{132,25,80,-778,-776,14,((498-rise)*4825.-2905)/456-2.001,true};
    double fixed=-1e9,early=-1e9,late=-1e9;
    for(double x:{.05,.1,.2,.3,.4,.55,.75,1.,1.25}){
       for(double z:{0.,.25,.60,1.})for(double dx:{-.14,0.,.04}){
          if(x*.82<dx)continue;
          Support h{{x*.82,x*.57},{dx,z},1-z};
          Bound p=price(r,h,true);
          fixed=max(fixed,p.speed(116*max(h.a.w,h.g.w),1.5));
          early=max(early,p.speed(116*h.a.w,1.5));
          late=max(late,p.speed(116*h.b.w,1.5));
       }
    }
    printf("fixed 1417 landing window all %.8f early %.8f late %.8f\n",fixed,early,late);
    assert(fixed<271.25);
}
}
#ifndef T11_LIP_LIBRARY
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    lip::run(lip::dir(176,176),1);
    lip::run(lip::dir(165,165),1);
    lip::run(lip::dir(160,160),1);
    lip::run(lip::dir(162,162),1);
    lip::run(lip::dir(164,164),1);
    lip::run(lip::dir(0,4095),{0,1});
    lip::check();
    necessary::solve();
    for(bool proj:{false,true})assert(patch1033::bound(lip::start,{284,-2272,2048,-2976,8832},proj));
}
#endif
