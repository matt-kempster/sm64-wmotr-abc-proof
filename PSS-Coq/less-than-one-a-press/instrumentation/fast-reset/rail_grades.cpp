// Bound the possible slope at the intermediate slide over ALL flight lengths.
// No claim that a contact, a turn or an immediate drop exists on that slope.
#define RAIL_SUPPORT_TILE 16
#define RAIL_REGIONS_LIBRARY
#include "rail_regions.cpp"

namespace sweep {
void grades(const char* boxes,const char* prior){
    map<int,I> heights;
    for(auto &u:tiles){
        auto it=heights.try_emplace(u.id,u.b.y);
        if(!it.second)it.first->second=hull(it.first->second,u.b.y);
    }
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)inc(n,k);
    map<int,Group> groups;
    string line;
    ifstream input(boxes);assert(input);
    while(getline(input,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream in(line);
        int id,n;Group g;
        in>>id>>g.face>>g.a>>g.b>>g.u>>g.count>>n
          >>g.area.x.l>>g.area.x.h>>g.area.y.l>>g.area.y.h>>g.area.z.l>>g.area.z.h;
        assert(in&&valid(g.area));
        groups.emplace(id,g);
    }
    assert(groups.size()==105);
    ifstream table(prior);assert(table);
    while(getline(table,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream in(line);
        int id,face,a,b,u,count,stage;
        string label;
        in>>label>>id>>face>>a>>b>>u>>count>>stage;
        assert(in&&label=="wide");
        if(stage!=5)continue;
        auto &g=groups.at(id);
        assert(g.face==face&&a==g.a&&b==g.b&&u==g.u&&count==g.count);
        for(int h=0;h<=1;h++){
            Target goal=h?tight:full;
            int turn=goal.turn(a,b);
            set<int> any,near;
            for(auto &[floor,range]:heights){
                auto &f=ts[floor];
                int gain=250+ground1033::milli(10.f*sqrtf(f.x*f.x+f.z*f.z));
                for(int t=2;t<=30;t++){
                    float high=g.area.y.h+reach[t].h;
                    if(range.l>high+80)continue;
                    int m=second(high,goal);
                    if(!m||u+gain+payoff(t+m,turn)<goal.speed)continue;
                    if(!plan(g,t,m,floor,goal,-65536,65535).ok())continue;
                    any.insert(floor);
                    // If the selected support is at most 100 below Mario,
                    // cap the intermediate height by that surface as well.
                    float top=min(high,range.h+100.01f);
                    if(g.area.y.l+reach[t].l>top+.01f)continue;
                    m=second(top,goal);
                    if(!m||u+gain+payoff(t+m,turn)<goal.speed)continue;
                    if(!plan(g,t,m,floor,goal,-65536,65535).ok())continue;
                    near.insert(floor);
                    break;
                }
            }
            printf("group %d target %d of %zu any %zu within100 %zu",id,h,heights.size(),any.size(),near.size());
            for(int i:near)printf(" %d",i);
            puts("");
        }
    }
}
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    edge1033::prepare();
    sweep::setupBands();
    sweep::grades(argv[1],argv[2]);
}
