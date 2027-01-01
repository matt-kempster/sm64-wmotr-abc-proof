// Recheck the FIRST reported overlap at each target, not every timing.
// Keep the incoming facing slice through both flights and the ground step.
#define RAIL_SUPPORT_TILE 16
#define RAIL_REGIONS_LIBRARY
#include "rail_regions.cpp"

namespace sweep {
struct ReplayWindow {
    Field s,tmp,p,contact;
    // Each flight has exactly one bounce and then a landing.
    template<class F>
    void trace(int f,int n,const vector<Speed> &v,int bottom,int endY,F land){
        p.clear();
        for(int i=1;i<=f&&!s.ids.empty();i++)
            evolve(s,tmp,v[i].d,dy(0,i),bottom,[&](Step a,int id,int k){
                if(i==f&&ts[id].y>=.9848077f)p.addCell(k,a);
            });
        for(int j=1;j<=n&&!p.ids.empty();j++)
            evolve(p,tmp,v[f+j].d,dy(f,j),endY,[&](Step a,int id,int k){
                if(j==n)land(a,id,k);
            });
    }
    int test(const Group &g,Pick w,int a,Target goal,bool small){
        int t=w.t,m=w.f+w.n,b=a+255;
        int before=max(0,gap(g.a,g.b,a,b)-512);
        int after=max(0,min({gap(a,b,goal.left,goal.right),
                gap(a,b,goal.left-65536,goal.right-65536),
                gap(a,b,goal.left+65536,goal.right+65536)})-512);
        int need=goal.speed-payoff(m,after)-10500;
        if(g.u+payoff(t,before)<need)return 0;
        // The intermediate yaw is measured BEFORE the second slide.
        // Grant only the initial ground turn on this leg.
        Target waypoint{a,b,need,I(0.f)};
        vector<Speed> v;
        for(int i=0;i<=t;i++)v.push_back(motion(g,i,t,true,waypoint,0,true));
        contact.clear();
        for(auto n:g.members)selectFloor(rowsIn[n].b,[&](Step u,I,int,int k,Step d){
            contact.addCell(k,launch1585::cut(u,d));
        });
        map<int,Step> landed;
        for(int i=1;i<t;i++){
            s.clear();s.join(contact);
            trace(i,t-i,v,-3050,-2765,[&](Step u,int,int k){
                if(u.y.h+238+shift(0,w.f).h+shift(w.f,w.n).h>=goal.y.l)
                    add(landed,k,u);
            });
        }
        if(landed.empty())return 1;
        Release d;
        groundStep(g,t,landed,d,a,b);
        if(d.parts.empty()||d.g.u+payoff(m,after)<goal.speed)return 2;
        s.clear();
        for(auto &[k,u]:d.parts)s.addCell(k,u);
        v.clear();
        for(int i=0;i<=m;i++)v.push_back(motion(d.g,i,m,true,goal,0));
        bool fit=false;
        trace(w.f,w.n,v,-2636,-2358,[&](Step u,int id,int){
            if(id==1033&&u.y.meets(goal.y)&&(!small||
                (u.x.meets({691.14f,691.26f})&&u.z.meets({-5777.92f,-5777.85f}))))fit=true;
        });
        return fit?4:3;
    }
};
void recheck(const char* path){
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)inc(n,k);
    ifstream in(path);assert(in);
    string row;
    ReplayWindow e;
    vector<Group> queue;
    for(auto &[key,g]:batches)queue.push_back(g);
    while(getline(in,row)){
        replace(row.begin(),row.end(),',',' ');
        istringstream line(row);
        Pick w[2];
        for(auto &v:w)line>>v.t>>v.lo>>v.hi>>v.u>>v.f>>v.n;
        string label;int id,f,a,b,u,count;
        line>>label>>id>>f>>a>>b>>u>>count;
        assert(line&&label=="wide");
        auto &g=queue.at(id);
        assert(g.face==f&&g.a==a&&g.b==b&&g.u==u&&g.count==count);
        for(int h=0;h<=1;h++)if(w[h].t){
            auto &v=w[h];
            assert(2<=v.t&&v.t<=30&&v.f>=1&&v.n>=1&&v.f+v.n<=30);
            assert(v.lo%256==0&&(v.hi+1)%256==0&&v.hi>=v.lo);
            int n[5]={};
            for(int l=v.lo;l<=v.hi;l+=256){
                int stage=e.test(g,v,l,h?tight:full,h);
                ++n[stage];
                if(stage==4)printf("overlap %d %d %d %d\n",id,h,l,l+255);
            }
            printf("checked %d %d %d %d %d %d %d %d %d %d\n",id,h,v.t,v.f,v.n,
                   n[0],n[1],n[2],n[3],n[4]);fflush(stdout);
        }
    }
    assert(wide==0);
}
}
int main(int argc,char **argv){
    if(argc!=3)return 1;
    link1033::affineContacts=true;
    edge1033::prepare();sweep::setupBands();sweep::envelopes();
    sweep::load(argv[1]);
    sweep::recheck(argv[2]);
}
