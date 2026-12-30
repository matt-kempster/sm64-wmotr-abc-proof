// Conditional eastward correction budget after the first rebound.
// Each tested record uses update 31 for the timer transfer to freefall.
// Keep the broad 1541 target, unsnapped Y, and trigonometric bins.
// Run with the two surfaces tables separately. See latepush.md.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "The interval checks require assertions and ordinary floating point."
#endif
#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
namespace push {
using namespace late;
using lift::clip;
struct Arrangement{
    int id,q,t;
    float minDown;
    Goal g;
    int last()const{return (t+3)/4;}
    int count()const{return (t+3)/4-g.age;}
    int steering()const{return 30-g.age;}
    int quarters(int j)const{return j<count()?4:1+(t-1)%4;}
    I x()const{return {g.x-1,g.x+1};}
    I z()const{return {g.z-1,g.z+1};}
    I y()const{return height(g.f,x(),z());}
};
vector<Arrangement> read(const string& dir,const char* logpath){
    auto rows=centers(dir,logpath);
    ifstream in(dir+"/late1541.csv");string line;
    assert(in&&getline(in,line));
    vector<Arrangement> all;
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream ss(line);
        int id,f,age,q,u,p,a,r,t,v,count;float d,l,h;
        assert(ss>>id>>f>>age>>q>>d>>l>>h>>u>>p>>a>>r>>t>>v>>count);
        auto g=rows.at(id-1);
        assert(f==g.f&&age==g.age);
        auto flight=times(g,{-1958,-1940},liftFor(age,{d,75}));
        assert(flight.lo==4*(a-1)+r&&flight.hi==4*(t-1)+v&&count==flight.n);
        for(int k=flight.lo;k<=flight.hi;k++)all.push_back({id,q,k,d,g});
    }
    assert(all.size()==987);
    return all;
}
float lastY(float y,float v,Arrangement a){
    for(int j=1;j<=a.count();j++){
        for(int i=0;i<a.quarters(j);i++)y+=v*.25f;
        v=gravity(v);
    }
    return y;
}
I upward(Arrangement a){
    // Grant every downward speed from 30 to 75 to all first quarters.
    // To land at the specified time, even the highest start must reach
    // -1958, and the lowest start cannot already be above -1940.
    // Retain the OUTSIDE endpoints of both monotone bisections.
    assert(a.minDown>=30);
    auto v=liftFor(a.g.age,{30,75});
    auto y=a.y();
    assert(lastY(y.h,v.h,a)>=-1958&&lastY(y.l,v.l,a)<=-1940);
    float lo=v.l,hi=v.h;
    for(int i=0;i<18;i++){
        float m=(lo+hi)*.5f;
        if(lastY(y.h,m,a)<-1958)lo=m;else hi=m;
    }
    v.l=lo;
    lo=v.l;hi=v.h;
    for(int i=0;i<18;i++){
        float m=(lo+hi)*.5f;
        if(lastY(y.l,m,a)>-1940)hi=m;else lo=m;
    }
    v.h=hi;return v;
}
struct Move{float offset,radius;I y,dx,dz;int j,k;};
pair<I,I> vel(Arrangement a,int j,double& maxEast){
    int i=min(a.steering(),j);
    int yaw=uint16_t(a.g.a);
    int low=max(yaw-16-513*i,65536+broad.low-513*(a.steering()-i));
    int high=min(yaw+16+513*i,65536+broad.high+513*(a.steering()-i));
    I s=clip(I(a.g.s)+I(-.125f-2.86f*j,.125f+.16f*j),
             broad.speed+I(-.16f*(a.count()-j),2.86f*(a.count()-j)));
    assert(s.l>100&&s.l<=s.h&&low<=high);
    I vx=late::empty,vz=late::empty;
    for(int d=low&~15;d<=high;d+=16){
        I u=s*sn(d),v=s*cs(d);
        if(j>a.steering()){u=u+I(-10,10)*sn(d+16384);v=v+I(-10,10)*cs(d+16384);}
        vx=hull(vx,u);vz=hull(vz,v);
    }
    maxEast=.25*double(vx.h)+.002;
    return {vx*.25f+I(-.002f,.002f),vz*.25f+I(-.002f,.002f)};
}
vector<Move> schedule(Arrangement a,double& need){
    need=broad.x.l-double(a.x().h);
    auto y=a.y();auto v=upward(a);
    vector<Move> moves;
    for(int j=1;j<=a.count();j++){
        double maxEast;
        auto [dx,dz]=vel(a,j,maxEast);
        // Keep the direct double sum used in late1541free.cpp independent
        // of the binary32 reverse coordinate boxes.
        need-=a.quarters(j)*maxEast;
        moves.push_back({60,50,y,0,0,j,0});moves.push_back({30,24,y,0,0,j,0});
        for(int k=1;k<=a.quarters(j);k++){
            y=y+v*.25f;
            moves.push_back({150,50,y,dx,dz,j,k});moves.push_back({30,50,y,0,0,j,k});
        }
        v={gravity(v.l),gravity(v.h)};
    }
    assert(y.meets({-1958,-1940}));
    return moves;
}

// At the start of a wall query all faces see the same point. Record
// each possible contact with that original cell. Also enclose the
// branch with NO east-facing triangle, retaining every other possible
// push in order. A real no-east branch is a subset of this enclosure.
struct Event{int i,id;Step p;};
void pushCheck(Step &p,Move m,int i,vector<Event>&e){
    assert(p.x.l<=p.x.h&&p.z.l<=p.z.h&&p.x.l> -8192&&p.x.h<8192&&p.z.l> -8192&&p.z.h<8192);
    I y=p.y+m.offset,ox=p.x,oz=p.z;
    auto crop=[](I u,int i){
        float lo=(i<<bits)-8192;
        return I(max(u.l,lo-1),min(u.h,lo+(1<<bits)));
    };
    for(int a=cell(int(p.x.l));a<=cell(int(p.x.h));a++)
    for(int b=cell(int(p.z.l));b<=cell(int(p.z.h));b++){
        I x=crop(p.x,a),z=crop(p.z,b),X=x,Z=z;
        for(auto t:grid[a+dim*b].w){
            if(y.l>t->high||y.h<t->low)continue;
            I d=x*t->x+y*t->y+z*t->z+t->o;
            if(d.l>m.radius||d.h< -m.radius)continue;
            I u=t->proj?z*(-1):x;
            bool skip=false;
            for(int j=0;j<3;j++){
                I side=(t->h[j]-y)*t->du[j]-(t->u[j]-u)*t->dh[j];
                if(!t->pos)side=side*(-1);
                if(side.l>0)skip=true;
            }
            if(skip)continue;
            e.push_back({i,t->id,{x,y,z}});
            if(t->x<=0){
                I q(0,m.radius-max(-m.radius,d.l));
                X=X+q*t->x;Z=Z+q*t->z;
            }
        }
        ox=hull(ox,X);oz=hull(oz,Z);
    }
    p.x=ox;p.z=oz;
}

// Stop before the first possible east-facing contact while going
// backward. An early stop for a wide box just gives more queries to
// the forward part of the calculation. No test needs the two parts
// to actually meet. Every real path must satisfy both parts.
int cutFor(const vector<Move>& steps,int n){
    Step p{broad.x,late::empty,broad.z};
    for(int i=int(steps.size())-1;i>=0;i--){
        auto m=steps[i];p.y=m.y;
        pre(p,m.offset,m.radius);
        vector<Event> e;Step probe=p;
        pushCheck(probe,m,i,e);
        for(auto ev:e)if(ts[ev.id].x>0)return i+1;
        p.x=p.x-m.dx;p.z=p.z-m.dz;
        if(i<10*n && (p.x.h>7400||p.z.h>6800))return i;
    }
    return 0;
}
const double nx[]={.639868,.350565,.104847},nz[]={-.768485,-.936538,-.994488};
const double origin[]={-1450.748,302.179,1364.845};
const double X[]={.640,.351,.105},Z[]={.769,.937,.995};
static const int ids[]={1292,1293,1296,1297,1298,1300};
int group(int f){for(int k=0;k<6;k++)if(ids[k]==f)return k/2;return -1;}
void checkPlanes(){
    for(const auto& b:blocks){
        set<int> seen;
        for(const auto* face:*b.walls)assert(seen.insert(face->id).second);
    }
    for(int i=0;i<6;i++){
        auto &w=ts[ids[i]];int k=i/2;
        assert(w.id==ids[i]&&w.y==0);
        assert(0<w.x&&w.x<X[k]&&0>w.z&&-w.z<Z[k]);
        assert(nx[k]*w.x+nz[k]*w.z>.9999);
        assert(abs(nx[k]-w.x)<.0000006&&abs(nz[k]-w.z)<.0000006&&
               abs(origin[k]-w.o)<.0005);
    }
}
struct Check{
    int cut=0,begin=999,last=-1;
    unsigned mask=0;
    double drift[3]={},need=0,xmax=0,zmax=0;
    Step slab=none;
};
Check assess(Arrangement a){
    Check result;
    auto steps=schedule(a,result.need);
    assert(steps.size()<=430);
    int end=result.cut=cutFor(steps,a.steering());
    assert(end<=196);
    Step p{a.x(),a.y(),a.z()},b=none;
    int first[]={999,999,999},last[]={-1,-1,-1};
    for(int i=0;i<end;i++){
        auto m=steps[i];p.y=m.y;
        p.x=clip(p.x+m.dx,{-8191.9995f,8191.9995f});
        p.z=clip(p.z+m.dz,{-8191.9995f,8191.9995f});
        vector<Event> orig;
        pushCheck(p,m,i,orig);
        // b omits ALL wall pushes starting with the first east-facing
        // hit. Advance only the ordinary motion, then add the bootstrap
        // envelope ONCE for walls through the PREVIOUS query only.
        Step query=none;
        if(b.x.l<=b.x.h){
            b.x=b.x+m.dx;b.z=b.z+m.dz;
            query={b.x+I(-1,252),m.y,b.z+I(-595,1)};
        }
        // The new first hit, if it is in this query, has no earlier
        // group correction. This branch includes all other contacts
        // sharing the same wall query.
        for(auto e:orig)if(ts[e.id].x>0){
            unite(query,e.p);unite(b,e.p);
        }
        if(query.x.l>query.x.h)continue;
        query.y=m.y;
        assert(query.x.l>=1700&&query.x.h<=5400&&query.z.l>=-1300&&query.z.h<=2450);
        assert(query.y.l+m.offset>=-8192&&query.y.h+m.offset<=8192);
        unite(result.slab,query);
        vector<Event> hits;
        pushCheck(query,m,i,hits);
        for(auto e:hits){
            int g=group(e.id);
            assert(g>=0&&104<=i&&i<=192);
            first[g]=min(first[g],i);last[g]=i;
            result.begin=min(result.begin,i);result.last=max(result.last,i);
            result.mask|=1u<<g;
        }
    }
    for(int k=0;k<3;k++)if(first[k]<=last[k]){
        assert(last[k]-first[k]+1<=100);
        double d=0;
        for(int i=first[k]+1;i<=last[k];i++){
            const auto& m=steps[i];
            // Only a quarter translation has nonzero dx or dz.
            // The interval already includes coordinate rounding.
            d+=max(0.,-nx[k]*m.dx.l-nz[k]*m.dz.h);
        }
        result.drift[k]=d;
        assert(d<(k==0?4.47:.001));
        // Include slack for the two other groups' projection errors.
        // The proof uses <=6 for A, <=1 for B and C. Dropping groups
        // with no possible hit gives a per-case displacement bound.
        double K=(200.5+(k==0?6:1))/.999;
        result.xmax+=K*X[k]+.2;
        result.zmax+=K*Z[k]+.2;
    }
    // Match LatePush.conclusion, rounding outwards to the CSV precision.
    // The two easier pairs alone suffice whenever the movement deficit
    // is below 931.851. Do not join the best push to a different timing.
    auto need=floor(result.need*1000),cap=ceil(result.xmax*1000);
    assert(cap<=224869&&ceil(result.zmax*1000)<=549246);
    assert(need>=452653);
    if(result.mask&4u)assert(need>=931851);
    else assert(cap<=203490);
    assert(need-cap>=249163);
    return result;
}
void run(vector<Arrangement> data){
    checkPlanes();
    vector<int> at;
    vector<Arrangement> jobs;
    // The flight upper bounds use the same widened launch magnitude
    // [30,75] for each first-contact quarter of a given example/time.
    map<pair<int,int>,int> index;
    for(auto a:data){
        auto key=make_pair(a.id,a.t);
        auto [p,added]=index.emplace(key,int(jobs.size()));
        if(added)jobs.push_back(a);
        at.push_back(p->second);
    }
    vector<Check> rows(jobs.size());
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(int j=0;j<int(jobs.size());j++)rows[j]=assess(jobs[j]);
    puts("id,first_q,landing_update,landing_q,cut_length,first_hit_check,last_hit_check,possible_groups,drift_A,drift_B,drift_C,east_upper,south_upper,east_needed_lower");
    for(int i=0;i<int(data.size());i++){
        auto a=data[i];auto result=rows.at(at[i]);
        printf("%d,%d,%d,%d,%d,",a.id,a.q,a.last(),a.quarters(a.count()),result.cut);
        if(result.mask)printf("%d,%d,",result.begin,result.last);
        else printf(",,");
        for(int k=0;k<3;k++)if(result.mask&(1u<<k))putchar('A'+k);
        for(int k=0;k<3;k++)printf(",%.4f",(result.mask&(1u<<k))?
              ceil((result.drift[k]+.000001)*10000)/10000:0.0);
        printf(",%.3f,%.3f,%.3f\n",ceil(result.xmax*1000)/1000,
               ceil(result.zmax*1000)/1000,floor(result.need*1000)/1000);
    }
    fprintf(stderr,"%zu input timings, %zu distinct reverse windows\n",data.size(),jobs.size());
}
}
int main(int argc,char**argv){assert(argc==3);setup();push::run(push::read(argv[1],argv[2]));}
