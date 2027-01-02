// Invert ACT_FREEFALL from the aligned 1033 arrival to an expired
// ACT_BUTT_SLIDE_AIR at the preceding movement boundary. Static only.
// See docs/t11-midair.md for coverage, overestimates and exclusions.
#define T11_FALL_LIBRARY
#include "t11_fall.cpp"
#include <iomanip>

namespace midair {
using namespace fall1033;

// Eight times the vertical speed, avoiding floats as keys. Gravity runs even
// on the rebound update *before* negating and halving its result.
set<int> speeds(bool released){
    set<int> held={-600},extra;
    for(int j=1;j<=30;j++){
        int start=min(16*j,300);
        for(int k=max(0,30-j);start-32*k> -600;k++){
            held.insert(start-32*k);
            // The slide has ACT_FLAG_CONTROL_JUMP_HEIGHT. One A release
            // can replace a gravity subtraction by division by four at
            // speed >20. The resulting speed is below 20. Freefall itself
            // lacks this action flag. Hence no more divisions on this leg.
            for(int i=0;i<k&&start-32*i>160;i++){
                int s=(start-32*i)/4-32*(k-i-1);
                if(s> -600)extra.insert(s);
            }
        }
    }
    for(int vy:held)extra.erase(vy);
    assert(held.size()==61&&*held.begin()==-600&&*held.rbegin()==300&&extra.size()==137);
    return released?extra:held;
}

V projection(const V& v){
    V a;
    for(auto p:v)if(axis(p)<=10550){
        assert(p.y.l>=-2650&&p.y.h<=225);
        p.x.h=min(p.x.h,(10550.f+p.z.h)*.5f+.01f);
        p.z.l=max(p.z.l,2.f*p.x.l-10550.f-.01f);
        insert(a,p);
    }
    return a;
}

V preBody(const V& v,float tol){
    return airprobe::invert(airprobe::invert(v,30,24,false,0,0,false,tol),
                            60,50,false,0,0,false,tol);
}
// If the surviving corners already span the entire cuboid, testing
// the other columns cannot narrow its hull.
bool clearAir(Step& p){
    if(p.x.w()*p.z.w()<100||p.x.w()*p.z.w()>50000)return freeAir(p);
    Step a=none;
    for(float x:{p.x.l,p.x.h})for(float z:{p.z.l,p.z.h}){
        Step c{x,p.y,z};
        if(!freeAir(c))return freeAir(p);
        unite(a,c);
    }
    return subset(p,a)||freeAir(p);
}
V airborne(const V& v){
    V a;
    for(auto p:v)if(clearAir(p))insert(a,p);
    if(a.size()>24)a={hull(a)};
    return a;
}

// The first eligible floor at each integer XZ column decides the
// transition, after the two body probes. For negative Y, truncation
// is upward. For all signs int(Y)<H-78 implies Y<H-77. Use -76.99
// as a generous upper bound on Y after skipping a higher floor.
// The strict test is performed on the upper endpoint in binary32.
// Retain ambiguous positions, including the threshold as a lower edge.
Step farOnly(Step p,set<int>&floors){
    crop(p);if(!valid(p))return none;
    int x0=int(p.x.l),z0=int(p.z.l),x1=int(p.x.h),z1=int(p.z.h);
    // If every tile misses the road then the two death-plane triangles
    // cover the whole box. Keep it even on an uncertain tile boundary.
    bool road=false;
    for(int i=pos(x0);i<=pos(x1)&&!road;i++)
    for(int j=pos(z0);j<=pos(z1);j++)if(top[i*K+j].count){road=true;break;}
    if(!road){
        for(int x:{x0,x1})for(int z:{z0,z1}){
            float h;int f=floorAt(x,p.y.h,z,h);
            assert((f==1652||f==1653)&&p.y.l-h>500);
            floors.insert(f);
        }
        return p;
    }
    Step out=none;
    for(int x=x0;x<=x1;x++)for(int z=z0;z<=z1;z++){
        I y=p.y;
        for(auto f:grid[box(x,z)].f)if(f->contains(x,z)){
            float h=f->floor(x,z);
            if(float(int(y.h))<h-78.f)continue;
            if(y.h-h>500.f){
                floors.insert(f->id);
                I take(max(y.l,h+499.99f),y.h);
                unite(out,{clip(p.x,span(x)),take,clip(p.z,span(z))});
                break;
            }
            if(float(int(y.l))>=h-78.f)break;
            y.h=min(y.h,h-76.99f);
            if(y.l>y.h)break;
        }
    }
    return out;
}

struct Result {
    int before=0,far=0;
    set<int> floors;
    V source;
};
struct Job {
    int fall8,q,d;
    map<int,Result> rows;
    Step six=none;
    double price=1e9;
    void solve(bool initial){
        Step p=goal.goal;p.y=p.y-depths[d];
        V v={p};
        // For a fixed uncapped final velocity, every possible duration
        // has the same suffix. Only the first movement has the >500 test.
        // A failed gate never removes an earlier start.
        for(int r=0;r<rows.rbegin()->first&&!v.empty();r++){
            auto dir=motion(r);
            I dy=max(-18.75f,r-fall8*.03125f);
            float tol=r<6?1.f:4.f;
            int k=r?4:q;
            for(int i=0;i<k&&!v.empty();i++){
                v=airprobe::freefall(v,dir,dy,goal.a0,goal.a1,r>0,r||i,tol);
                V tmp;
                for(auto u:v){
                    u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
                    crop(u);if(!valid(u))continue;
                    if(i+1<k&&!clearAir(u))continue;
                    insert(tmp,u);
                }
                v.swap(tmp);
                if(v.size()>24)v={hull(v)};
            }
            auto it=rows.find(r+1);
            if(it!=rows.end()&&!v.empty()){
                auto &s=it->second;
                s.before=v.size();
                V gated;
                for(auto u:v)insert(gated,farOnly(u,s.floors));
                s.far=gated.size();
                if(s.far){
                    s.source=preBody(gated,tol);
                    if(32*r-fall8!=300)s.source=airborne(s.source);
                    if(!initial)s.source=projection(s.source);
                }
            }
            // Rewind from the ungated set, including flight starts
            // rejected here. This is a *continuing* freefall.
            v=airborne(preBody(v,tol));
            if(r==5){
                six=hull(v);
                for(auto a:v)price=min(price,axis(a));
            }
            if(!initial&&r>=5)v=projection(v);
        }
    }
};

void go(string dest,bool released,bool initial){
    setup();alt::indexBlocks();launch1585::build();
    for(int a=goal.a0;a<=goal.a1;a++){
        assert(sn(a)==sn(goal.a0)&&cs(a)==cs(goal.a0));
        assert(sn(a+16384)==cs(a)&&cs(a+16384)==-sn(a));
    }
    for(float r:{50.f,24.f})Barrier{r,10126}.check(-2115,700);
    for(int r=6;r<32;r++){
        auto d=motion(r);
        assert(d.z.l-2.*d.x.h>139);
    }
    for(float r:{50.f,24.f})Barrier{r,10550}.check(-2650,700);
    for(int r=0;r<34;r++){
        auto d=motion(r);
        assert(d.z.l-2.*d.x.h>130);
    }
    auto ys=speeds(released);
    map<int,set<int>> needs;
    for(int vy:ys)for(int n=1;n<=34;n++)needs[32*(n-1)-vy].insert(n);
    // Representative all-terminal last six for every n >= 35.
    // Only 32 moves from the end are needed for the in-bounds cut.
    needs[32*34-300].insert(6);
    vector<Job> jobs;
    for(auto &[fall8,durations]:needs)
    for(int q=1;q<=4;q++)for(int d=0;d<4;d++){
        Job j{fall8,q,d,{}};
        for(int n:durations)if(ys.count(32*(n-1)-fall8))j.rows[n]={};
        if(fall8==32*34-300&&!j.rows.count(6))j.rows[6]={};
        jobs.push_back(j);
    }
    #pragma omp parallel for num_threads(6) schedule(dynamic)
    for(int i=0;i<int(jobs.size());i++){
        jobs[i].solve(initial);
#ifdef REPORT_PROGRESS
        if(i%100==0)fprintf(stderr,"job %d of %zu\n",i,jobs.size());
#endif
    }
    string basename=dest+(released?"/t11-release":initial?"/t11-initial":"/t11-midair");
    ofstream out(basename+"-boxes.csv"),table(basename+".csv");
    assert(out&&table);
    out<<"vy,n,q,depth,box,xlo,xhi,ylo,yhi,zlo,zhi\n"<<setprecision(9);
    table<<"vy,n,q,depth,before,far,source,floors\n";
    int total[36]={},eligible[36]={},far[36]={},open[36]={},count[36]={};
    double price[36]={},height[36]={};
    fill(price,price+36,1e9);fill(height,height+36,1e9);
    for(auto &j:jobs){
        for(auto &[n,s]:j.rows){
            int vy=32*(n-1)-j.fall8;
            if(!ys.count(vy))continue;
            int d=depths[j.d].l;
            ++total[n];eligible[n]+=s.before>0;far[n]+=s.far>0;open[n]+=!s.source.empty();
            count[n]+=s.source.size();
            table<<vy*.125<<','<<n<<','<<j.q<<','<<d<<','<<s.before<<','<<s.far<<','<<s.source.size()<<',';
            for(int f:s.floors)table<<(f==*s.floors.begin()?"":"|")<<f;
            table<<'\n';
            int b=0;
            for(auto a:s.source){
                out<<vy*.125<<','<<n<<','<<j.q<<','<<d<<','<<b++<<','
                   <<a.x.l<<','<<a.x.h<<','<<a.y.l<<','<<a.y.h<<','<<a.z.l<<','<<a.z.h<<'\n';
            }
            if(n>=32&&valid(j.six)){
                price[n]=min(price[n],j.price);
                height[n]=min(height[n],double(j.six.y.l));
            }
        }
        if(j.fall8==32*34-300&&valid(j.six)){
            price[35]=min(price[35],j.price);
            height[35]=min(height[35],double(j.six.y.l));
        }
    }
    out.close();table.close();assert(out&&table);
    printf("Vertical speeds %zu, shared suffixes %zu\n",ys.size(),jobs.size());
    puts("n,rows,before,far,source,boxes");
    for(int n=1;n<=34;n++){
        assert(total[n]==16*int(ys.size()));
        printf("%d,%d,%d,%d,%d,%d\n",n,total[n],eligible[n],far[n],open[n],count[n]);
    }
    for(int n=32;n<=35;n++){
        printf("%d at last six, P >= %.6f, Y >= %.6f\n",n,price[n],height[n]);
        if(n==35)assert(price[n]>10126&&height[n]>=-2145&&price[n]<1e9);
    }
}
}
int main(int argc,char**argv){
    if(argc!=2&&argc!=3)return 2;
    string mode=argc==3?argv[2]:"";
    if(argc==3&&mode!="--released"&&mode!="--initial")return 2;
    midair::go(argv[1],mode=="--released",mode=="--initial");
}
