// Reach the measured T11 landing after exactly one ordinary bounce.
// First intersect Y and the joint steering/speed bound. Restore wall
// and floor geometry only on survivors. Never create starting states.
#define RAIL1033_EDGE_LIBRARY
#include "rail1033_edge.cpp"
namespace bounce1033 {
using namespace launch1585;
using namespace ground1033;
constexpr int bottom=-2800,topY=-200,N=130;
const twin::Test targetBox={{{691.1456298828125f,691.2503662109375f},-2347.314453125f,{-5777.91162109375f,-5777.8544921875f}},{301.07996f,301.11005f},-13872,-13857};
int indexY(float y){return clamp(int(floor(y))-bottom,0,topY-bottom);}
struct Case{
    int f,n,q;  // first bounce on f, touchdown n movements later on quarter q
    I bounce,launch;
};
vector<Case> trials;
constexpr int cut=topY-bottom+1;
int most[cut],need[cut];
struct Origin{M m;int time;Step drop;};
vector<Origin> feasible;
void enumerate(){
    // Both legs begin at a movement boundary. After the bounce
    // the upward velocity is half the post-gravity downward speed.
    double D=0;
    for(int f=1;f<=60;f++){
        double h=min(18.75,double(f-1)),D2=0;
        if(f==60)assert(-325-D-h+81 < -2600);
        for(int n=1;n<=70;n++){
            double u=min(18.75,n-1-min(9.375,.5*f));
            for(int q=1;q<=4;q++){
                float y=targetBox.goal.y.l+D2+q*u;
                I b(y-32,y+1);
                assert(b.l>-2600);
                if(n==70)assert(b.l>-240);
                // Allow a snap of 79.02 on the first collision, and all
                // four first-contact quarters. At least one extra unit.
                I start=b+I(D+h-81,D+4*h+1);
                if(start.l> -325)continue;
                assert(start.l>=bottom&&b.l<=-240);
                trials.push_back({f,n,q,b,start});
                int i=indexY(start.l);
                most[i]=max(most[i],n+f);
            }
            D2+=4*u;
        }
        D+=4*h;
    }
    for(int i=1;i<cut;i++)most[i]=max(most[i],most[i-1]);
    fill_n(need,cut,N+1);
    cost.resize(N+1);
    for(int n=1;n<=most[cut-1];n++){
        for(int k=0;k<=min(513*n,32768);k++){
            int v=boost(n,k)-1347*n;
            if(n>1&&k<int(cost[n-1].size()))assert(v>=cost[n-1][k]);
            cost[n].push_back(v);
        }
    }
}
void collect(const char *where){
    filesystem::current_path(where);
    auto records=readStarts();assert(records.size()==402571);
    int rows=0,active=0,ok=0;
    for(auto &b:records){
        M m=b.m;
        for(int t=b.t+1;t<=3795&&abs(m.s)>=240;t++){
            if(frame(m)<0)break;
            rows++;
            assert(m.y+238< -325);
            if(m.s<0||m.y+238<bottom)continue;
            int k=max(0,abs(int(s16(m.a+13863)))-527);
            int n=most[indexY(m.y+238)];
            if(n==0||k>513*n||m.s+11+.16*n<301.07)continue;
            M a=m;
            wall(a.x,a.y+60,a.z,50,0);
            wall(a.x,a.y+30,a.z,24,0);
            float y;a.f=floorAt(a.x,a.y,a.z,y);assert(a.f);
            int launch=edge1033::first(a);
            if(launch+cost[n][k]<301080)continue;
            active++;
            Step drop=late::none;
            auto z=edge1033::heights(a,false,true,&drop);
            if(z.l>z.h||z.h<bottom)continue;
            n=most[indexY(z.h)];
            if(n==0||k>513*n||launch+cost[n][k]<301080)continue;
            int l=0;
            while(l+1<n){
                int mid=(l+n)/2;
                if(513*mid>=k&&launch+cost[mid][k]>=301080)n=mid;else l=mid;
            }
            ok++;assert(valid(drop)&&drop.y.l==z.l&&drop.y.h==z.h);
            feasible.push_back({m,n,drop});
            for(int i=indexY(z.l);i<=indexY(z.h);i++)need[i]=min(need[i],n);
        }
    }
    assert(rows==27125855);
    printf("Ground endpoints %d, coarsely compatible %d, possible lift and duration %d, fallbacks %lld\n",rows,active,ok,edge1033::overflow);
}
// Rewind one common suffix for every group with the same touchdown
// quarter and vertical velocity. Keep the shortest timer for any
// earlier movement shared by a group, so supports may be overcounted.
struct Result{
    int n,f,q;
    set<int> ids;
    Step cover=late::none;
};
float fall(Case c){return c.n-1-min(c.f*.5f,9.375f);}
void rewind(vector<Case> batch, vector<Result> &out){
    int q=batch[0].q,steps=0;
    float rate=fall(batch.front());
    for(auto c:batch){
        assert(c.q==q&&fall(c)==rate);
        steps=max(steps,c.n);
        out.push_back({c.n,c.f,c.q,{}});
    }
    assert(steps<=21);
    Step g=targetBox.goal;g.y=g.y-I(0,30.51f);
    twin::V path={g};
    for(int r=0;r<steps;r++){
        auto d=twin::step(r,targetBox.speed,targetBox.a0,targetBox.a1);
        float dy=max(-18.75f,r-rate);
        int count=r?4:q;
        bool poll=true;
        for(auto c:batch)if(c.n>r&&c.n+c.f-r<=30)poll=false;
        for(int j=0;j<count;j++){
            path=twin::full(twin::full(path,30,50,8,0,0),150,50,8,0,0);
            twin::V tmp;
            for(auto p:path){
                p.x=p.x-d.x;p.z=p.z-d.z;p.y=p.y-dy+I(-.002f,.002f);
                crop(p);if(!valid(p))continue;
                if(j+1<count){if(!twin::freeAir(p))continue;}
                else if(poll&&!alt::nearby(p))continue;
                twin::insert(tmp,p);
            }
            path=tmp;
            if(j+1==count){
                path=twin::full(twin::full(path,30,24,8,0,0),60,50,8,0,0);
                for(auto &u:out)if(u.n==r+1){
                    for(auto p:path)for(const auto &t:tiles){
                        if(!p.y.meets(t.b.y)||ts[t.id].y<.9848077f)continue;
                        auto a=launch1585::cut(t.b,p);
                        if(valid(a)){u.ids.insert(t.id);late::unite(u.cover,a);}
                    }
                }
                if(r+1<steps){
                    tmp.clear();for(auto p:path)if(twin::freeAir(p))twin::insert(tmp,p);
                    path=tmp;
                }
            }
            if(path.empty())return;
            if(path.size()>12)path={twin::hull(path)};
        }
    }
}
// A necessary lower bound on Z, allowing every optional wall push.
// Keep every triangle in the query's grid cell whose height interval
// overlaps the first leg. No X, side, order or facing test is needed.
// Raw distance is in [-r,r]. A negative-Z normal can therefore take
// at most 2*r*abs(nz) plus rounding off the coordinate.
double minusZ[dim];
double probe(double z,int radius){
    double out=1e6;
    for(int j=0;j<dim;j++){
        double lo=(j<<bits)-8192;
        if(lo+128<z)continue;
        out=min(out,max(z,lo-1)-2*radius*minusZ[j]-.1);
    }
    assert(out<1e5);return out;
}
double lowerZ[21];
void forward(){
    for(int j=0;j<dim;j++)for(int i=0;i<dim;i++){
        double sum=0;
        const auto &list=grid[i+dim*j].w;
        assert(list.size()<128);
        for(auto t:list)if(t->low<=-1300&&t->high>=-2500&&t->z<0)
            sum+=-double(t->z)+.00005;
        minusZ[j]=max(minusZ[j],sum);
    }
    double z=-4300;
    // Positive target >=301.07 over <=61 updates implies >=291
    // throughout. Include the first ground turn and every air turn.
    assert(most[cut-1]<=61);
    for(int f=1;f<=20;f++){
        float cosine=1;
        int turn=512+513*f;
        for(int a=-4196-turn;a<=-4196+turn;a++)cosine=min(cosine,cs(a));
        assert(cosine>0);
        z=probe(probe(z,50),24);
        lowerZ[f]=1e6;
        for(int q=0;q<4;q++){
            z=probe(probe(z+291.*cosine/4-.01,50),50);
            lowerZ[f]=min(lowerZ[f],z);
        }
    }
}
void invert(vector<Case>& jobs){
    map<pair<int,float>,vector<Case>> group;
    for(auto c:jobs)group[{c.q,fall(c)}].push_back(c);
    vector<vector<Case>> work;
    for(auto &[k,items]:group)work.push_back(items);
    vector<vector<Result>> results(work.size());
    printf("Distinct suffixes %zu\n",work.size());fflush(stdout);
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(int i=0;i<int(work.size());i++)rewind(work[i],results[i]);
    map<int,int> count,kept;
    int live=0,left=0;
    forward();
    map<int,double> upperZ;
    double gap=1e6,maxZ=-1e6,minY=1e6;
    set<int> floorIds;
    for(auto &list:results)for(auto &u:list){
        count[u.n]++;
        if(u.ids.empty())continue;
        kept[u.n]++;live++;
        assert(u.f>=1 && u.f<=20 && u.cover.y.l>=-2400);
        double hi=u.cover.z.h;
        upperZ.emplace(u.f,hi);
        upperZ[u.f]=max(upperZ[u.f],hi);
        gap=min(gap,lowerZ[u.f]-hi);maxZ=max(maxZ,hi);
        minY=min(minY,double(u.cover.y.l));
        floorIds.insert(u.ids.begin(),u.ids.end());
        if(lowerZ[u.f]>hi)continue;
        left++;
        printf("first %d second %d quarter %d",u.f,u.n,u.q);
        u.cover.show();
        printf(" floors");for(int id:u.ids)printf(" %d",id);
        puts("");
    }
    for(auto &[n,k]:count)printf("after %d moves, retained %d of %d triples\n",n,kept[n],k);
    printf("Before forward Z comparison: %d of %zu, minimum Y %.6f, maximum Z %.6f\n",live,jobs.size(),minY,maxZ);
    printf("Candidate floors");for(int id:floorIds)printf(" %d",id);puts("");
    printf("bounce_update forward_min_Z backward_max_Z minimum_gap\n");
    for(auto [f,hi]:upperZ)printf("%d %.5f %.5f %.5f\n",f,lowerZ[f],hi,lowerZ[f]-hi);
    printf("Remaining timings %d; smallest separation %.6f\n",left,gap);
    assert(live>0&&left==0&&gap>0);
}
void check(const char *where,bool partitions=false){
    vector<Case> jobs;
    edge1033::prepare();alt::indexBlocks();
    assert(reverseCheck()>0);
    enumerate();
    printf("Timing triples %zu, maximum air length %d\n",trials.size(),most[cut-1]);fflush(stdout);
    collect(where);
    map<int,set<int>> allowed;
    int timed=0,flat=0;
    set<int> starts;map<int,Step> src;Step release=late::none;
    for(auto c:trials){
        int f=c.f,n=c.n,q=c.q;
        int threshold=*min_element(need+indexY(c.launch.l),need+indexY(c.launch.h)+1);
        if(f+n<threshold)continue;
        timed++;
        bool found=false;
        for(auto &t:tiles)if(ts[t.id].y>=.9848077f&&t.b.y.meets(c.bounce)){
            found=true;break;
        }
        if(!found)continue;
        flat++;
        int i=0;bool match=false;
        for(auto &[p,n1,drop]:feasible){
            ++i;
            if(n1>n+f||!drop.y.meets(c.launch))continue;
            assert(p.a==-4196);
            match=true;starts.insert(i);
            late::unite(release,drop);
            auto a=src.emplace(p.f,late::none);
            late::unite(a.first->second,{p.x,p.y,p.z});
        }
        if(!match)continue;
        jobs.push_back(c);
        allowed[n].insert(f);
    }
    printf("Timings after joint stick and launch Y %d, flat support anywhere %d\n",timed,flat);
    printf("Exact height overlaps %zu, endpoints %zu, yaw -4196\n",jobs.size(),starts.size());
    for(auto &[k,v]:src){printf("floor %d",k);v.show();puts("");}
    printf("Launch cover");release.show();puts("");
    if(partitions){
        map<int,Step> groups;map<int,int> counts;
        for(int i:starts){
            auto &u=feasible[i-1];
            int h=int(floor(u.drop.y.h/16))*16;
            late::unite(groups.emplace(h,late::none).first->second,u.drop);
            counts[h]++;
        }
        for(auto [k,s]:groups){
            printf("%d %d %.0f %.0f %.0f %.0f %.0f %.0f\n",k,counts[k],
                floor(s.x.l),ceil(s.x.h),floor(s.y.l),ceil(s.y.h),floor(s.z.l),ceil(s.z.h));
        }
        return;
    }
    fflush(stdout);
    assert(valid(release)&&release.z.l>=-4300&&release.y.h<=-1451&&edge1033::overflow==0);
    for(auto &[n,fs]:allowed){
        printf("second leg %d first leg",n);
        for(auto f:fs)printf(" %d",f);
        puts("");
    }
    fflush(stdout);invert(jobs);
}
}
int main(int argc,char **argv){
    if(argc!=2&&(argc!=3||string(argv[2])!="partitions"))return 2;
    bounce1033::check(argv[1],argc==3);
}
