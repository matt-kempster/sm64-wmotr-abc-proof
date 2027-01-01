// The four short direct timings left by flight_direct.cpp. Keep each
// initial tile, launch speed slice and sequence of 16-yaw trig bins
// independent. At high positive speed update_air_with_turn can lose
// at most 0.35 + 1.5 + 1 per movement, rounded up here to 3.
#define FLIGHT_CENSUS_LIBRARY
#include "flight_census.cpp"
namespace short1033 {
using namespace census;
constexpr int goal=246806;
struct Scan {
    census::Engine engine;
    int n;
    long long hardHits=0,paths=0,landings=0,hits=0;
    // For any apparent match, split the source into unit squares,
    // and each subsequent speed into further half-unit intervals.
    int initialKey,initialSpeed;
    array<int,4> directions;
    set<array<int,6>> checks;
    long long refined=0,extraHard=0;
    Step onFloor=late::none;
    void step(const Places &src,int t,int lo,int hi,int floorSpeed,int cap,bool fine=false){
        int l=max(lo-513,face-513*(n-t)),r=min(hi+513,face+513*(n-t));
        for(int b=l&~15;b<=r;b+=16){
            if(fine&&b!=directions[t])continue;
            directions[t]=b;
            int a=max(l,b),z=min(r,b+15);
            int u=max(floorSpeed-3000,goal-payoff(n-t,distanceTo(a,z,face)));
            int v=cap+payoff(1,gap(lo,hi,a,z));
            for(int low=u;low<=v;low+=(fine?500:v-u+1)){
                int high=fine?min(low+500,v):v;
                Arc arc;
                arc.admit(b,a,z,high,low);
                engine.s.clear();
                for(auto &[k,p]:src)engine.s.addCell(k,p);
                if(t==n&&!fine)paths++;
                engine.advance(engine.s,arc,dy(0,t),-2640,fine?extraHard:hardHits,
                    [&](Step p,int id,int){
                        if(t!=n||id!=1033||ts[id].y>.9848078f)return;
                        if(fine){refined+=patch(p);return;}
                        landings++;unite(onFloor,p);
                        if(patch(p)){
                            hits++;
                            checks.insert({initialKey,initialSpeed,directions[1],
                                           directions[2],directions[3],n});
                        }
                    });
                if(t<n&&!engine.s.ids.empty()){
                    Places next;
                    for(int k:engine.s.ids)next.emplace(k,engine.s.p[k]);
                    step(next,t+1,a,z,low,high,fine);
                }
            }
        }
    }
    void run(const Saved &s,FILE *out){
        auto &g=s.g;
        n=s.i==1300?2:3;
        assert(g.a>-15000&&g.b<-12000);
        engine.walls=true;
        int left=goal-payoff(n,0);
        int bins=0;
        checks.clear();refined=extraHard=0;directions.fill(0);
        paths=landings=hits=hardHits=0;onFloor=late::none;
        for(int k=left;k<=g.u;k+=500){
            bins++;
            for(auto &[tile,p]:s.cells){
                initialKey=tile;initialSpeed=k;
                step({{tile,p}},1,g.a-512,g.b+512,k,min(k+500,g.u));
            }
        }
        for(auto &[key,k,a,b,c,m]:checks){
            assert(m==n);directions={0,a,b,c};
            auto p=s.cells.at(key);
            for(float x=floorf(p.x.l);x<=p.x.h;x++)
            for(float z=floorf(p.z.l);z<=p.z.h;z++){
                Step q{clip(p.x,{x,x+1}),p.y,clip(p.z,{z,z+1})};
                step({{key,q}},1,g.a-512,g.b+512,k,min(k+500,g.u),true);
            }
        }
        fprintf(out,"%d,%d,%d,%d,%d,%d,%d,%d,%lld,%lld,%lld,%lld,%zu,%lld\n",
                s.i,n,goal,left,g.u,cost(g,n,false),s.tiles,bins,paths,
                hardHits,landings,hits,checks.size(),refined);
        fflush(out);
        printf("group %d paths %lld landing %lld hit %lld refined %lld",
               s.i,paths,landings,hits,refined);
        if(landings)onFloor.show();
        puts("");fflush(stdout);
    }
};
}
int main(int argc,char **argv){
    assert(argc==3);
    link1033::affineContacts=true;
    edge1033::prepare();
    for(int n=0;n<=3;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    short1033::Scan scan;
    FILE *out=fopen(argv[2],"wx");assert(out);
    fprintf(out,"group,landing,goal,startMin,startCap,budget,tiles,bins,paths,hard,landings,overlaps,checks,refined\n");
    int count=0;
    for(auto &s:census::input(argv[1]))if(s.i>=1300&&s.i<=1303){
        scan.run(s,out);++count;
    }
    assert(!ferror(out)&&fclose(out)==0&&count==4&&link1033::wide==0);
    printf("optional lists %lld\n",link1033::optionalLists);
}
