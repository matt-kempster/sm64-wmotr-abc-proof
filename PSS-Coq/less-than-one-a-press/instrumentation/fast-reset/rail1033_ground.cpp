// Compare the whole archive, allowing 1..4 ground quarters before
// the drop, all horizontal wall pushes, and any uninterrupted air length.
// No control or position is supplied. See docs/rail-window.md for the model.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Enable assertions and binary32 math
#endif
#include "return_bank.h"

namespace ground1033 {
using Wide = __int128;
constexpr int B=51200;
constexpr int limit=80; // the last height gate must be above the entire archive
constexpr int target=301080; // speed in thousandths
vector<vector<int>> cost(limit);

// The per-tick facing error is <=1.01, with at most 513 turn per tick.
// At least A/B of accumulated lateral input is needed. The circle bound
// and triangle inequality leave at most sqrt(1.000001*n*n-(A/B)^2)
// units of forward input. Round 1500 times that root UP by squaring.
int boost(int n,int turn){
    int A=max(0,100*turn-101*n);
    Wide D=Wide(1000001)*n*n*B*B-Wide(1000000)*A*A;
    assert(D>=0);
    int l=-1,h=n*1501;
    while(l+1<h){
        int mid=(l+h)/2;
        if(Wide(4)*mid*mid*B*B>=9*D)h=mid;else l=mid;
    }
    assert(Wide(4)*h*h*B*B>=9*D);
    return h;
}

// A negative scalar cannot be treated as a positive scalar with the
// same facing. Before the positive loss factor, the two components
// divided by abs(speed) are within .30 of (-sin,-cos), even allowing
// 10 lateral units. See the error budget in docs/rail-window.md.
// Enlarge to .32. In each rectangle (which misses the origin) angles
// vary monotonically along each edge. The corner tests bound atan2s
// by monotonicity of the checked table, allowing for angle wrap.
int reverseCheck(){
    assert(gArctanTable[0]==0&&gArctanTable[1024]==8192);
    for(int i=0;i<1024;i++)assert(gArctanTable[i]<=gArctanTable[i+1]);
    int margin=32768;
    for(int a=0;a<65536;a+=16){
        float x=sn(a),z=cs(a);
        double d=double(x)*x+double(z)*z;
        assert(.999999<=d&&d<=1.000001);
        for(float dx:{-.32f,.32f})for(float dz:{-.32f,.32f}){
            int error=int(s16(angle(-z+dz,-x+dx)-(a+32768)));
            margin=min(margin,16384-abs(error)-15-512);
        }
    }
    assert(margin>0);
    return margin;
}

int milli(float v){return int(ceil(double(v)*1000));}

struct Bin{
    int pos=0,neg=0,passed=0;
    int best=-1000000,turn=0,post=0,grade=0;
    M m{};string source;int row=0,t=0;
    void test(const Record &r,M a,int j,int f,int n,int k){
        if(a.s<0){neg++;return;}
        pos++;
        // Give full acceleration 10, no friction and .250 total
        // for perpendicular carry and rounding, independently of turn.
        float x=ts[f].x,z=ts[f].z;
        int g=milli(10.f*sqrtf(x*x+z*z));
        int v=milli(a.s)+250+g+cost[n][k];
        passed+=v>=target;
        if(v>best){
           best=v;m=a;source=r.src;row=r.id;t=j;turn=k;post=f;grade=g;
        }
    }
};

// Widen the final yaw box symmetrically around -13863. For a fixed
// start and flight length, cost is nonincreasing with required turn.
// Find the first half-width admitting even a scalar pass. The arc
// constraints do not guarantee the actual collision history.
struct Radius{
    static constexpr int search=2048;
    int first=search+1,n=0,gap=0,budget=0,upper=0,post=0,t=0,row=0;
    M m{};string source;
    void check(const Record &b,M p,int sample,int f,int moves,int distance){
        if(p.s<0||distance>first+512+513*moves)return;
        float x=ts[f].x,z=ts[f].z;
        int u=milli(p.s)+250+milli(10.f*sqrtf(x*x+z*z));
        auto &arc=cost[moves];
        int threshold=target-u;
        if(arc.front()<threshold)return;
        int k=int(upper_bound(arc.begin(),arc.end(),threshold,greater<int>())-arc.begin())-1;
        int width=max(0,distance-512-k);
        if(width>=first)return;
        first=width;n=moves;gap=distance;budget=k;upper=u+arc[k];
        post=f;m=p;source=b.src;row=b.id;t=sample;
    }
    void print()const{
        assert(first>15&&first<=search);
        printf("First scalar pass at half-width %d; n%d; original gap %d; air budget %d; upper_milli %d; post floor %d; %s row %d sample %d",
               first,n,gap,budget,upper,post,source.c_str(),row,t);
        m.print();puts("");
    }
};
// A second, independent target. Land ANYWHERE on 1033 and launch
// immediately with facing -13810 and speed at least +302. No condition
// on either X/Z, the outgoing vector, camera, or stored slide yaw.
// Keep speed and direction correlated by grouping possible landing yaws.
struct Exit {
    static constexpr int center=-13810,lo=center-512,hi=center+512;
    static constexpr int width=64, size=(hi-lo)/width+1;
    int top[size]{},moves[size]{};
    long long positive=0,negative=0;
    int count=0;
    double bottom[limit+1],ceiling[limit+1];
    void setup(){
        const auto &t=ts[1033];
        int cells=0;
        for(int x=656;x<=993;x++)for(int z=-5798;z<=-5544;z++)
            if(t.contains(x,z)){
                float y=t.floor(x,z);
                assert(-2358<=y&&y<=-2266);cells++;
            }
        for(auto p:t.v)assert(656<=p.x&&p.x<=993&&-5798<=p.z&&p.z<=-5544);
        float g=10.f*sqrtf(t.x*t.x+t.z*t.z);
        float gx=g*sn(t.ang),gz=g*cs(t.ang);
        assert(-1.645f<=gx&&gx<0 && gz<=-1.737f &&
               double(gx)*gx+double(gz)*gz<=5.76);
        assert(double(gx)>=-1.645&&double(gz)<=-1.737);
        printf("Exit check: %d rail cells, gx %.9f gz %.9f\n",cells,gx,gz);
        assert(cells>0);
        double d=0;
        for(int n=1;n<=limit;n++){
            double h=min(18.75,double(n-1));
            bottom[n]=-2699+d+h;ceiling[n]=-1960+d+4*h;
            d+=4*h;
        }
    }
    void check(const M &m){
        assert(m.y<bottom[limit]);
        int dist=abs(int(s16(m.a-center)));
        int n=max({1,(dist-1024+512)/513,int(lower_bound(ceiling+1,ceiling+limit+1,m.y)-ceiling)});
        if(n>=limit||m.y<bottom[n])return;
        count++;
        int f=m.f;
        if(m.s>0){
            M q=m;
            wall(q.x,q.y+60,q.z,50,0);
            wall(q.x,q.y+30,q.z,24,0);
            float h;f=floorAt(q.x,q.y,q.z,h);assert(f);
        }
        int launch=milli(m.s)+250+milli(10.f*sqrtf(ts[f].x*ts[f].x+ts[f].z*ts[f].z));
        for(;n<limit&&m.y>=bottom[n];n++){
            if(m.s<0){negative++;continue;}
            positive++;
            for(int i=0;i<size;i++){
                int a=lo+width*i,b=min(hi,a+width-1);
                // Minimal circular gap to [a,b], then grant the first ground turn.
                int yaw=center+int(s16(m.a-center));
                int gap=min({abs(int(s16(m.a-a))),abs(int(s16(m.a-b))),
                             yaw>=a&&yaw<=b?0:32768});
                int k=max(0,gap-512);
                if(k>513*n)continue;
                int v=launch+cost[n][k];
                if(v>top[i]){top[i]=v;moves[i]=n;}
            }
        }
    }
    static pair<int,int> projection(int a,int b){
        // After steering, the unit vector has Z >= (cos-.051)/1.01.
        // Its west component is <= 1-Z^2/2. See docs/rail-window.md.
        int z=1000;
        for(int u=a;u<=b;u++){
            assert(sn(u)<-.88f&&cs(u)>.17f&&cs(u)<.45f);
            z=min(z,int(floor(1000*(double(cs(u))-.051)/1.01))-1);
        }
        assert(z>0);
        long long num=1645LL*(2000000-z*z)-1737LL*z*2000;
        int d=int((num+1999999)/2000000);
        return {z,d};
    }
    void report(){
        printf("Exit check: %d turn and Y compatible, %lld positive and %lld negative pairs\n",count,positive,negative);
        printf("landing_lo landing_hi air_moves landing_milli z_min_milli slope_milli exit_milli\n");
        int best=0;
        for(int i=0;i<size;i++){
            int a=lo+width*i,b=min(hi,a+width-1);
            auto [z,d]=projection(a,b);
            // For v >= 290, the quadratic remainder is < .010.
            // Give .020 more for all component and norm roundoff.
            assert(d>0&&top[i]>=290000);
            int exit=top[i]+d+30;
            printf("%d %d %d %d %d %d %d\n",a,b,moves[i],top[i],z,d,exit);
            best=max(best,exit);
        }
        printf("Maximum exit ceiling in thousandths %d\n",best);
        assert(best<302000);
    }
};
void survey(const char *where){
    Radius radius;
    init();filesystem::current_path(where);
    Exit exit;exit.setup();
    auto records=readStarts();assert(records.size()==402571);
    Bin bins[limit];
    int count=0,screened=0,switched=0;
    double minY[limit+1],maxY[limit+1];
    double drop=0;
    for(int n=1;n<=limit;n++){
        // Enter air at vy=0. The last movement takes 1..4 quarters.
        // Final Y is -2347.314453125. Allow up to 79 for a snap, plus
        // one terminal quarter (18.75) if using the previous floor.
        // Each of three preceding ground quarters can rise 79 or
        // descend 100. Include at least one unit of extra slack.
        double h=min(18.75,double(n-1));
        minY[n]=-2688+drop+h;maxY[n]=-2042+drop+4*h;
        drop+=4*h;
        if(n==limit)break;
        for(int k=0;k<=min(513*n,32768);k++)
            cost[n].push_back(boost(n,k)-1347*n);
        assert(is_sorted(cost[n].begin(),cost[n].end(),greater<int>()));
    }
    float highest=-1e5;
    for(auto &b:records){
        M m=b.m;
        for(int t=b.t+1;t<=3795&&abs(m.s)>=240;t++){
            if(frame(m)<0)break;
            ++count;highest=max(highest,m.y);
            assert(m.y<minY[limit]&&239<=abs(m.s)&&abs(m.s)<=401);
            // Include the entire target yaw bin, a 512 ground turn,
            // and 513 per air movement, including the landing update.
            exit.check(m);
            int distance=abs(int(s16(m.a+13863)));
            int k=max(0,distance-527),wide=max(0,distance-512-Radius::search);
            int n=max({1,(wide+512)/513,int(lower_bound(maxY+1,maxY+limit+1,m.y)-maxY)});
            if(n>=limit||m.y<minY[n])continue;

            // Both body probes can change the selected slope. Requery
            // it in the static mesh, even if far below Mario.
            M q=m;
            wall(q.x,q.y+60,q.z,50,0);
            wall(q.x,q.y+30,q.z,24,0);
            float height;
            int f=floorAt(q.x,q.y,q.z,height);
            assert(f);
            bool seen=false;
            for(;n<limit&&m.y>=minY[n];n++){
                radius.check(b,m,t,f,n,distance);
                if(k>513*n)continue;
                if(!seen){screened++;switched+=f!=m.f;seen=true;}
                bins[n].test(b,m,t,f,n,k);
            }
        }
    }
    printf("Endpoints %d; turn and Y compatible %d; changed support %d; highest Y %.9f; Y required at %d+ >= %.2f\n",
           count,screened,switched,highest,limit,minY[limit]);
    printf("Negative sign margin %d yaw units\n",reverseCheck());
    printf("n positive negative remaining upper_milli turn grade_milli post_floor source row sample x y z speed yaw floor\n");
    int passed=0;long long pos=0,neg=0;
    for(int n=1;n<limit;n++){
        const auto &u=bins[n];if(!u.pos&&!u.neg)continue;
        printf("%d %d %d %d",n,u.pos,u.neg,u.passed);
        if(u.pos){
            printf(" %d %d %d %d %s %d %d",u.best,u.turn,u.grade,u.post,u.source.c_str(),u.row,u.t);
            u.m.print();
        }
        puts("");
        passed+=u.passed;pos+=u.pos;neg+=u.neg;
    }
    printf("Positive pairs %lld; negative pairs %lld; passes %d\n",pos,neg,passed);
    radius.print();
    exit.report();
    assert(count==27125855&&passed==0);
}
}
#ifndef RAIL1033_GROUND_LIBRARY
int main(int argc,char**argv){
    if(argc!=2){cerr<<"usage: rail1033_ground path/to/corner-study\n";return 2;}
    ground1033::survey(argv[1]);
}
#endif
