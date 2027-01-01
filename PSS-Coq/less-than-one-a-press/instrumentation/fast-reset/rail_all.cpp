// Return to the original positive-speed ground endpoints. No one-flight filter.
#define RAIL1033_FIRST_LIBRARY
#include "rail1033_first.cpp"
namespace allRail {
using namespace first1033;
using Key=tuple<float,float,float,float,int,int>;
struct Candidate {
    int id=0,t=0,cap=0;
    long long src[2]={};
};
map<Key,Candidate> pool;
struct Counts{
    long long n=0,pos=0,height=0,rough=0,budget=0,drop=0;
    void show(const char* tag){
        printf("%s total %lld positive %lld height %lld rough %lld budget %lld drop %lld\n",
               tag,n,pos,height,rough,budget,drop);
    }
} stats[2];
const int target=300500;
constexpr int lo=-14322,hi=-13298;
int angle(int a){return max(0,abs(int(s16(a+13810)))-512-1024);}
int budget[61][30781];
int inc(int n,int k){
    if(k>n*513)return -1000000;
    int &u=budget[n][k];
    return u?u:(u=spend(n,k));
}
void accept(M m,int id,int t,int raw,bool unpriced=false){
    auto &s=stats[raw];s.n++;
    if(m.s<=0)return;
    s.pos++;
    if(m.y < -3170)return;
    s.height++;
    if(!unpriced&&m.s<269) return;
    s.rough++;
    assert(m.s<=401);
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    float h;
    m.f=floorAt(m.x,m.y,m.z,h);
    if(!m.f)return;
    int cap=edge1033::first(m);
    if(!unpriced&&cap+10500+inc(60,angle(m.a))<target)return;
    s.budget++;
    auto &p=pool[{m.x,m.y,m.z,m.s,m.a,m.f}];
    p.id=id;p.t=t;p.cap=cap;p.src[raw]++;
}
void collect(const char *path,bool unpriced=false){
    auto cwd=filesystem::current_path();
    filesystem::current_path(path);auto starts=readStarts();filesystem::current_path(cwd);
    assert(starts.size()==402571);
    for(int j=0;j<int(starts.size());j++){
        auto &r=starts[j];M m=r.m;
        accept(m,j,r.t,1,unpriced);
        for(int t=r.t+1;t<=3795&&abs(m.s)>=240;t++){
            if(frame(m)<0)break;
            accept(m,j,t,0,unpriced);
        }
    }
    assert(stats[0].n==27125855);
    stats[0].show("Projected");stats[1].show("Raw");
    printf("Distinct %zu\n",pool.size());fflush(stdout);
}
Step takeoff(M a){
    auto [vx,vz]=edge1033::velocity(a);
    Step s={a.x,a.y,a.z},exit=late::none;
    I norm=ts[a.f].y;
    for(int q=1;q<=4&&valid(s);q++){
        auto move=[&](I v){return slack(scale(v*.25f,norm.l,norm.h),.002f);};
        Step p={s.x+move(vx),s.y,s.z+move(vz)};
        Step next=late::none;
        I normal=late::empty;
        wallPass(p,30,24,[&](Step c){
            wallPass(c,60,50,[&](Step w){
                selectFloor(w,[&](Step b,I h,int id,int tile,Step drop){
                    if(b.y.h>h.l+100.f)unite(exit,launch1585::cut(b,drop));
                    if(q==4||b.y.l>h.h+100.f)return;
                    b.y=clip(h,b.y+I(-100.01f,79.01f));
                    if(valid(b)){unite(next,b);normal=hull(normal,ts[id].y);}
                });
            });
        });
        s=next;norm=normal;
    }
    return exit;
}
void scan(const char* file){
    FILE* o=fopen(file,"wx");assert(o);
    int pass=0,all=0;
    for(auto &[k,r]:pool){
        auto [x,y,z,v,a,f]=k;
        Step p=takeoff({x,y,z,v,a,f});
        all++;if(!(all%100000)) {printf("scanned %d remain %d\n",all,pass);fflush(stdout);}
        if(!valid(p)||p.y.h< -2930)continue;
        pass++;
        for(int j=0;j<2;j++)stats[j].drop+=r.src[j];
        fprintf(o,"%d,%d,%d,%d,%d,%lld,%lld,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",
            r.id,r.t,f,a,r.cap,r.src[0],r.src[1],p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
    }
    printf("After drop %d wide %lld\n",pass,wide);
    stats[0].show("Projected");stats[1].show("Raw");
    assert(wide==0 && ferror(o)==0);
    if(fclose(o)!=0)throw runtime_error("output");
}
}
#ifndef RAIL_ALL_LIBRARY
int main(int argc,char**argv){
    if(argc!=3&&!(argc==4&&string(argv[3])=="unpriced"))return 1;
    link1033::affineContacts=true;
    first1033::initialize();
    allRail::collect(argv[1],argc==4);
    allRail::scan(argv[2]);
}
#endif
