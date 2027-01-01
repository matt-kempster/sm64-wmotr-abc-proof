// One incoming airborne butt slide to the slope of the cheaper finish.
// Independently re-open the fourth-quarter velocity and path filters.
#define RAIL_DROP_LIBRARY
#include "rail_drop.cpp"
namespace feed {
using namespace drop1509;
int check(const drop1509::Launch& a,sweep::Target target,int last,bool exact=false){
    const auto& g=a.g;
    sweep::Field s,tmp,p;
    for(auto &[k,u]:a.cells)s.addCell(k,u);
    vector<sweep::Speed> v;
    for(int t=0;t<=last;t++)v.push_back(motion(g,t,last,true,target,0,true));
    int latest=0;
    set<pair<int,int>> timings,cell;
    auto land=[&](Step u,int id,int f,int t){
        if(id!=1033||(exact&&t!=last))return;
        int turn=max(0,gap(g.a,g.b,target.left,target.right)-512);
        if(g.u+payoff(t,turn)<target.speed)return;
        latest=max(t,latest);
        timings.emplace(f,t);
        if(u.x.h>=680&&u.x.l<=681&&u.z.h>=-5776&&u.z.l<=-5775&&
           u.y.h>=-2348.82&&u.y.l<=-2348.81)cell.emplace(f,t);
    };
    for(int f=1;f<=last&&!s.ids.empty();f++){
        p.clear();
        evolve(s,tmp,v[f].d,dy(0,f),-3100,[&](Step u,int id,int key){
            if(ts[id].y>=.9848077f)p.addCell(key,u);
            else land(u,id,0,f);
        });
        for(int t=f+1;t<=last&&!p.ids.empty();t++){
            evolve(p,tmp,v[t].d,dy(f,t-f),-2550,[&](Step u,int id,int){
                land(u,id,f,t);
            });
        }
    }
    printf("%s %d %d %d horizon %d landing timings %zu latest %d cell timings %zu",
           exact?"exact":"target",target.left,target.right,target.speed,last,timings.size(),latest,cell.size());
    for(auto [f,t]:cell)printf(" %d/%d",f,t);
    puts("");
    fflush(stdout);
    return latest;
}
void run(const char* file,const char* path){
    sweep::load(file);
    assert(batches.size()==105);
    auto cwd=filesystem::current_path();filesystem::current_path(path);
    auto starts=readStarts();filesystem::current_path(cwd);
    assert(starts.size()==402571);
    for(int id:{33,35}){
        auto &group=next(batches.begin(),id)->second;
        // Even +0.16 per air movement for 30 movements needs 280.2.
        auto a=departures(id,group,starts,true,280.);
        printf("first quarter %d\n",a.firstQuarter);
        assert(a.firstQuarter==4);
        assert(a.g.a>=(id==33?-10415:-10201)&&a.g.b<=(id==33?-10269:-10108));
        assert(a.g.u<=(id==33?292538:291603));
        int latest=check(a,{-14322,-13298,285000,{-2358,-2266}},30);
        assert(latest==(id==33?16:21));
        // Narrow the target after establishing a common time limit.
        for(int speed:{290000,292000,294299}){
            sweep::Target goal{-13863,-13863,speed,{-2358,-2266}};
            int end=check(a,goal,latest);
            if(speed==294299)assert(end==0);
            // Rebuild the steering envelope with the exact last update.
            int turn=max(0,gap(a.g.a,a.g.b,goal.left,goal.right)-512);
            for(int t=1;t<=end;t++)if(a.g.u+payoff(t,turn)>=speed)
                check(a,goal,t,true);
        }
    }
    assert(wide==0&&optionalLists==0);
}
}
int main(int argc,char**argv){
    assert(argc==3);
    link1033::affineContacts=true;
    edge1033::prepare();sweep::setupBands();sweep::envelopes();
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    feed::run(argv[1],argv[2]);
}
