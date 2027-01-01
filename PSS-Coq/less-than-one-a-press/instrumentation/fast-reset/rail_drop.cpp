// The 1509 groups. Use only actual fourth-quarter drop cells from
// the archived ground projections, preserving the height of Mario's feet.
#define RAIL_REMOTE_LIBRARY
#include "rail_remote.cpp"

namespace drop1509 {
using namespace sweep;
using return1512::Scan;
using return1512::Range;
struct Launch {
    map<int,Step> cells;
    Group g;
    int drops=0, survivors=0,firstQuarter=4;
    void insert(int q,int floor,Step p){
        assert(q>=1 && q<=4 && floor==1653);
        firstQuarter=min(firstQuarter,q);
        ++drops;
        unite(g.area,p);
        // p already passed the exact column test. Split directly at
        // tile boundaries without asking a coarser floor table again.
        for(int x=(int(p.x.l)+8192)/side;x<=(int(p.x.h)+8192)/side;x++)
        for(int z=(int(p.z.l)+8192)/side;z<=(int(p.z.h)+8192)/side;z++){
            float l=x*side-8192,r=z*side-8192;
            add(cells,x*stride+z,{clip(p.x,{l-1,l+side}),p.y,clip(p.z,{r-1,r+side})});
        }
    }
};
Launch departures(int no,const Group& origin,const vector<Record>& starts,bool fine,double minimum=287.98){
    assert(origin.face==1509);
    struct Bin {Range b; int lo=32768,hi=-32769;};
    map<pair<int,int>,Bin> bins;
    for(int i:origin.members){
        auto &r=rowsIn[i];auto &v=starts.at(r.id);M m=v.m;
        for(int t=v.t+1;t<=r.t;t++){int status=frame(m);assert(status>=0);}
        wall(m.x,m.y+60,m.z,50,0);wall(m.x,m.y+30,m.z,24,0);
        float h;m.f=floorAt(m.x,m.y,m.z,h);
        assert(m.y==h&&m.f==r.f&&m.a==r.a&&edge1033::first(m)==r.u);
        auto &u=bins[fine?pair{i,0}:pair{int(m.x)/4,int(m.z)/4}];
        u.b.reach(m,h,r.count);
        u.lo=min(u.lo,m.a);u.hi=max(u.hi,m.a);
    }
    Scan s;Launch a;
    for(auto &[key,v]:bins){
        auto &b=v.b;
        int n=a.drops;
        set<pair<float,float>> possible;
        auto collect=[&](int q,int id,Step p,I,I){a.insert(q,id,p);};
        if(!fine){
            s.onDrop=collect;
            s.check(1509,b.p,b.x,b.z,2,b.ceiling);
        }else{
            // For the original goal use 300.500 - 9.181 - 3.322 =
            // 287.997 with .017 slack. Cheaper targets specify a new
            // minimum explicitly. Only split velocity boxes
            // that actually cleared the road with the same start.
            s.onDrop=[&](int,int,Step,I x,I z){possible.emplace(x.l*4,z.l*4);};
            s.check(1509,b.p,b.x,b.z,2,b.ceiling,minimum);
            s.onDrop=collect;
            for(auto [x,z]:possible)s.check(1509,b.p,{x,x+2},{z,z+2},.125f,b.ceiling,minimum);
        }
        if(n==a.drops)continue;
        a.survivors+=b.n;
        a.g.u=max(a.g.u,b.ceiling);
        a.g.a=min(a.g.a,v.lo);a.g.b=max(a.g.b,v.hi);
    }
    printf("start %d distinct %zu projections %lld remaining %d drops %d tiles %zu yaw %d %d cap %d",
           no,origin.members.size(),origin.count,a.survivors,a.drops,a.cells.size(),a.g.a,a.g.b,a.g.u);
    a.g.area.show();puts("");fflush(stdout);
    for(auto &[k,p]:a.cells){printf("cell %d",k);p.show();puts("");}
    if(minimum==287.98)assert(a.firstQuarter==4);
    return a;
}

using Pair=pair<int,int>;
using Locations=map<Pair,Step>;
int duration(float h){
    for(int i=30;i>=2;i--)if(h+reach[i].h>=full.y.l)return i;
    return 0;
}
struct Flight {
    Field s,tmp,p;
    Field q;
    int hit=0;
    // After the second departure, bound the time to the second bounce.
    // Its height fixes how many further moves can still land on the rail.
    void test(Release &d,int f,int t,int r){
        auto &g=d.g;
        int cap=duration(g.area.y.h);
        int turn=max(0,gap(g.a,g.b,full.left,full.right)-512);
        assert(g.a>=-27000&&g.b<=6000);
        int need=2;
        while(need<=30&&g.u+payoff(need,turn)<full.speed)need++;
        q.clear();
        for(auto &[k,u]:d.parts)q.addCell(k,u);
        int longest=0,at=0,after=0,count=0;
        set<int> steep;
        int steps=0;
        float height=-8192;
        for(int b=1;b<cap&&!q.ids.empty();b++){
            auto v=motion(g,b,cap,true,full,0);
            evolve(q,tmp,v.d,dy(0,b),-2636,[&](Step u,int id,int){
                if(ts[id].y<.9848077f){steep.insert(id);return;}
                ++count;
                int n=min(cap-b,maxAfter(b,u.y.h));
                if(n>0&&b+n>longest){longest=b+n;at=b;after=n;height=u.y.h;}
            });
            steps=b;
        }
        printf("check %d %d %d %d %d %d %d %d %d %d %d %d %.9g %d %d\n",f,t,r,
               g.a,g.b,g.u,turn,cap,need,count,at,after,height,longest,
               longest?g.u+payoff(longest,turn):0);
        printf("flight %d %d %d %d",f,t,r,steps);
        g.area.show();printf(" steep");for(int id:steep)printf(" %d",id);puts("");
        if(longest>=need)hit++;
    }
    void join(const Group &g,int f,int t,const Locations &lands){
        // Keep landing triangle and tile through the two body queries,
        // then classify by gap to the slope actually used for acceleration.
        map<tuple<int,int,int,int>,Step> post;
        for(auto &[where,v]:lands)pollBody(v,[&](Step p){
            selectFloor(p,[&](Step c,I h,int id,int tile,Step){
                for(int far:{0,1}){
                    Step j=c;
                    if(far)j.y.l=max(c.y.l,nextafterf(h.l+100.f,INFINITY));
                    else j.y.h=min(c.y.h,h.h+100.f);
                    add(post,make_tuple(far,where.first,id,tile),j);
                }
            });
        });
        map<Pair,Arrival> plans;
        int polled[2]={},viable[2]={},launch[2]={};
        int best[2]={};float top[2]={-8192,-8192};
        Release out[2];
        for(auto &[k,u]:post){
            auto [r,land,id,tile]=k;
            polled[r]++;
            int m=duration(u.y.h+238);
            if(!m)continue;
            auto it=plans.try_emplace(Pair(id,m));
            auto &v=it.first->second;
            if(it.second)v=plan(g,t,m,id,full,-65536,65535);
            if(!v.ok())continue;
            viable[r]++;
            Locations cur;
            cur.emplace(Pair(id,tile),u);
            for(int q=1;q<=4&&!cur.empty();q++){
                Locations next;
                for(auto &[j,b]:cur){
                    float norm=ts[j.first].y;
                    Step w{b.x+slack(v.x*norm,.002f),b.y,b.z+slack(v.z*norm,.002f)};
                    wallPass(w,30,24,[&](Step a){wallPass(a,60,50,[&](Step z){
                        selectFloor(z,[&](Step c,I h,int id2,int tile2,Step drop){
                            if(c.y.h>h.l+100.f){
                                Step d=launch1585::cut(c,drop);
                                if(valid(d)){
                                    top[r]=max(top[r],d.y.h);
                                    int n=duration(d.y.h);
                                    if(n){
                                        int turn=max(0,gap(v.low,v.high,full.left,full.right)-512);
                                        int bound=v.peak+payoff(n,turn);
                                        best[r]=max(best[r],bound);
                                        if(bound>=full.speed){
                                            ++launch[r];
                                            out[r].keep(v,d,tile2);
                                        }
                                    }
                                }
                            }
                            if(q==4||c.y.l>h.h+100.f)return;
                            c.y=clip(h,c.y+I(-100.01f,79.01f));
                            if(c.y.h+80*(3-q)>=-2524)add(next,Pair(id2,tile2),c);
                        });
                    });});
                }
                cur.swap(next);
            }
        }
        for(int r:{0,1})if(polled[r]){
            printf("join %d %d %d %zu %d %d %.4f %d %d %zu\n",
                f,t,r,lands.size(),polled[r],viable[r],top[r],best[r],launch[r],out[r].parts.size());
            if(launch[r])test(out[r],f,t,r);
            fflush(stdout);
        }
    }
    void run(const Launch& a,int bonus){
        auto &g=a.g;
        for(auto &[k,u]:a.cells)s.addCell(k,u);
        vector<Speed> v;
        for(int t=0;t<=30;t++)v.push_back(motion(g,t,60,false,full,bonus));
        for(int f=1;f<30&&!s.ids.empty();f++){
            p.clear();first1033::Range hits;
            evolve(s,tmp,v[f].d,dy(0,f),-3050,[&](Step u,int id,int key){
                if(ts[id].y>=.9848077f){hits.record(id,u);p.addCell(key,u);}
            });
            hits.show("first",f);
            for(int t=f+1;t<=30&&!p.ids.empty();t++){
                Locations lands;
                evolve(p,tmp,v[t].d,dy(f,t-f),-2765,[&](Step u,int id,int key){
                    int m=duration(u.y.h+238);
                    if(m&&g.u+bonus+payoff(t+m,full.turn(g.a,g.b))>=full.speed)add(lands,Pair(id,key),u);
                });
                if(!lands.empty())join(g,f,t,lands);
            }
        }
        printf("overlaps %d\n",hit);
    }
};
void run(const char* archive,const char* path,int id,string mode){
    return1512::classify(false);
    for(int r:{0,1}){
        int gain=0;
        for(auto &[floor,h]:return1512::supports[r]){
            auto &v=ts[floor];
            gain=max(gain,250+ground1033::milli(10.f*sqrtf(v.x*v.x+v.z*v.z)));
        }
        printf("grade %d %d\n",r,gain);
        assert(gain==(r?3063:3322));
    }
    load(archive);
    assert(batches.size()==105);
    auto cwd=filesystem::current_path();filesystem::current_path(path);
    auto starts=readStarts();filesystem::current_path(cwd);
    assert(starts.size()==402571);
    auto &group=next(batches.begin(),id)->second;
    auto a=departures(id,group,starts,false);
    if(mode=="fine")a=departures(id,group,starts,true);
    else{
        // Less precise control. Grant all starts the best speed
        // and facing interval from the original group.
        a.g.a=group.a;a.g.b=group.b;a.g.u=group.u;
    }
    assert(a.g.area.y.h+166 < -2000);
    Flight e;e.run(a,mode=="loose"?10500:3322);
    assert(wide==0&&optionalLists==0);
}
}
#ifndef RAIL_DROP_LIBRARY
int main(int argc,char**argv){
    if(argc!=4&&argc!=5)return 1;
    string mode=argc==5?argv[4]:"fine";
    if(mode!="fine"&&mode!="coarse"&&mode!="loose")return 1;
    int id=stoi(argv[3]);assert(id==33||id==35);
    link1033::affineContacts=true;
    edge1033::prepare();sweep::setupBands();sweep::envelopes();
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    drop1509::run(argv[1],argv[2],id,mode);
}
#endif
