// Follow only the five exact timing pairs retained by t11_feed.cpp.
// Check the same goal once without local yaw labels as a positive control.
#define RAIL_DROP_LIBRARY
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Need assertions, binary32 arithmetic and -ffp-contract=off"
#endif
#include "rail_drop.cpp"
namespace narrow1033 {
using namespace sweep;
constexpr int yaw=-13863, need=290000;
struct Band {
    int low=INT_MAX,high=INT_MIN,peak=0;
    map<int,Step> pos;
};
// On each update, keep only 16-unit trig bins with sufficient turning
// time and speed, both from the launch and from the previous label.
struct Arc {
    int low=INT_MAX,high=INT_MIN,peak=0;
    I x=late::empty,z=late::empty;
    void admit(int b,int start,int end,int cap,int lo){
        low=min(low,start);high=max(high,end);peak=max(peak,cap);
        I v(lo*.001f-.005f,cap*.001f+.005f);
        x=hull(x,v*sn(b));z=hull(z,v*cs(b));
    }
    Move velocity() const {
        return {slack(x*.25f,.002f),slack(z*.25f,.002f)};
    }
};
// Narrow an intermediate air update only. Keep all pushes at the
// body checks and during a possible landing update, since a later
// landing in that update may replace a hard hit. In either quarter
// probe take the last returned contact. The upper probe wins.
template<class F> void probeWall(Step p,int up,F emit){
    crop(p);if(!valid(p))return;
    twin::Side hits[128];
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
        int u=i*128-8192,v=j*128-8192;
        I x=clip(p.x,{float(u-1),float(u+128)});
        I z=clip(p.z,{float(v-1),float(v+128)});
        bool free=true;
        int n=twin::hits({x,p.y+up,z},50,grid[i+dim*j].w,
                         {{-30000,30000},0,{-30000,30000}},hits,free);
        // Broad tiles can make more than 128 contact lists possible.
        // Keep all optional pushes and grant no hard-hit exclusion.
        if(n<0){
            assert(affineContacts);
            wallPass(p,up,50,[&](Step q){emit(q,-1);});
            return;
        }
        if(free)emit(Step{x,p.y,z},0);
        for(int k=0;k<n;k++){
            auto &h=hits[k];
            intersectAffine(h,x,p.y+up,z,50);
            Step q{h.x,p.y,h.z};
            if(valid(q))emit(q,h.count>4?-1:(h.count==1?h.u:h.w));
        }
    }
}
struct ContactsByYaw {
    map<int,pair<int,int>> ranges;
    void include(int face,int lo,int hi){
        auto &r=ranges.try_emplace(face,lo,hi).first->second;
        r.first=min(r.first,lo);r.second=max(r.second,hi);
    }
};
void cruise(Field& s,Field& tmp,const Arc& arc,float vy,int test,ContactsByYaw& log){
    auto d=arc.velocity();
    probeField(s,tmp,60,50);probeField(s,tmp,30,24);
    for(int q=1;q<=4&&!s.ids.empty();q++){
        tmp.clear();
        for(int k:s.ids){
            auto &a=s.p[k];
            Step w{a.x+d.x,a.y+vy+I(-.002f,.002f),a.z+d.z};
            probeWall(w,150,[&](Step b,int upper){probeWall(b,30,[&](Step c,int lower){
                int wall=upper?upper:lower;
                if(wall>0){
                    int normal=ts[wall].ang;
                    bool hard=true;
                    for(int i:{-65536,0,65536})
                        if(gap(arc.low,arc.high,normal+i,normal+i)<=24576)hard=false;
                    if(hard){
                        log.include(wall,arc.low,arc.high);
                        if(test==2||(test==1&&wall==1042))return;
                    }
                }
                selectFloor(c,[&](Step p,I h,int,int key,Step){
                    if(p.y.h>h.l){
                        p.y.l=max(p.y.l,h.l);tmp.addCell(key,p);
                    }
                });
            });});
        }
        s.swap(tmp);
    }
}
struct Search {
    Field work,tmp;
    // A stronger stress test. Drop the destination and the requested
    // landing speed. Give the air update every heading in its full cone
    // and every speed from the first slide's 280 floor (minus 3.0 per
    // update, plus rounding slack) up to the launch cap plus .16 per
    // update. Require only an eligible first bounce on update 2 or 3.
    void broad(const drop1509::Launch& a,int id,int f,int test){
        work.clear();
        for(auto &[k,p]:a.cells)work.addCell(k,p);
        const auto &g=a.g;
        ContactsByYaw log;
        set<int> floors;
        for(int t=1;t<=f;t++){
            Arc arc;
            int lo=g.a-512-513*t,hi=g.b+512+513*t;
            for(int b=lo&~15;b<=hi;b+=16)
                arc.admit(b,max(lo,b),min(hi,b+15),g.u+160*t,279980-3000*t);
            if(t<f)cruise(work,tmp,arc,dy(0,t),test,log);
            else evolve(work,tmp,arc.velocity(),dy(0,t),-3100,
                [&](Step,int floor,int){
                    if(ts[floor].y>=.9848077f)floors.insert(floor);
                });
        }
        printf("broad %d first %d wall %d floors",id,f,test);
        for(auto floor:floors)printf(" %d",floor);
        puts("");fflush(stdout);
        assert(test?floors.empty():(floors==set<int>{1512,1514,1516}));
    }
    bool check(const drop1509::Launch &a,int group,int f,int n,int width,int test){
        auto &g=a.g;
        vector<Band> cur={{g.a-512,g.b+512,g.u,a.cells}};
        int until=0,rail=0,hits=0;
        Step end=late::none;
        printf("group %d timing %d/%d bin %d wall %d",group,f,n,width,test);
        ContactsByYaw log;
        for(int t=1;t<=n&&!cur.empty();t++){
            int l=max(g.a-512-513*t,yaw-513*(n-t));
            int h=min(g.b+512+513*t,yaw+513*(n-t));
            assert(-32768<=l&&h<0); // a single signed yaw range
            vector<Band> next;
            for(int lo=l&-width;lo<=h;lo+=width){
                work.clear();Arc arc;
                for(auto &s:cur){
                    int first=max({l,lo,s.low-513}),last=min({h,lo+width-1,s.high+513});
                    if(first>last)continue;
                    bool can=false;
                    for(int b=first&~15;b<=last;b+=16){
                        int u=max(first,b),v=min(last,b+15);
                        int before=max(0,gap(g.a,g.b,u,v)-512);
                        int prev=gap(s.low,s.high,u,v);
                        int after=gap(u,v,yaw,yaw);
                        int cap=min(g.u+payoff(t,before),s.peak+payoff(1,prev));
                        int minimum=need-payoff(n-t,after);
                        if(cap<minimum)continue;
                        arc.admit(b,u,v,cap,minimum);
                        can=true;
                    }
                    if(can)for(auto &[k,p]:s.pos)work.addCell(k,p);
                }
                if(work.ids.empty())continue;
                Band out{arc.low,arc.high,arc.peak,{}};
                float vy=t<=f?dy(0,t):dy(f,t-f);
                if(test>=0&&t!=f&&t!=n)cruise(work,tmp,arc,vy,test,log);
                else evolve(work,tmp,arc.velocity(),vy,-3100,
                    [&](Step p,int id,int k){
                        if(t==f&&ts[id].y>=.9848077f)add(out.pos,k,p);
                        if(t==n&&id==1033){
                            ++rail;unite(end,p);
                            if(p.x.h>=680&&p.x.l<=681&&p.z.h>=-5776&&p.z.l<=-5775&&
                               p.y.h>=-2348.82&&p.y.l<=-2348.81)++hits;
                        }
                    });
                if(t!=f&&t<n)for(int k:work.ids)add(out.pos,k,work.p[k]);
                if(!out.pos.empty())next.emplace_back(move(out));
            }
            cur.swap(next);
            printf(" %zu",cur.size());until=t;
        }
        printf(" stop %d rail %d cell %d",until,rail,hits);
        if(rail)end.show();
        if(test>0)for(auto &[wall,range]:log.ranges)
            printf(" w%d (%d) [%d,%d]",wall,ts[wall].ang,range.first,range.second);
        puts("");fflush(stdout);
        return hits>0;
    }
};
void run(const char *archive,const char *path){
    load(archive);assert(batches.size()==105);
    auto cwd=filesystem::current_path();filesystem::current_path(path);
    auto starts=readStarts();filesystem::current_path(cwd);
    assert(starts.size()==402571);
    Search s;
    for(int id:{33,35}){
        auto &g=next(batches.begin(),id)->second;
        auto a=drop1509::departures(id,g,starts,true,280.);
        assert(a.firstQuarter==4);
        for(int f:{2,3})for(int test:{0,1,2})s.broad(a,id,f,test);
        for(int n:{11,12,13}){
            if(n==12&&id==35)continue;
            int f=n==13?3:2;
            assert(s.check(a,id,f,n,32768,-1));
            assert(s.check(a,id,f,n,32768,0));
            assert(!s.check(a,id,f,n,32768,1));
            s.check(a,id,f,n,512,0);
            assert(!s.check(a,id,f,n,512,1));
            assert(!s.check(a,id,f,n,512,2));
        }
    }
    assert(wide==0&&optionalLists==0);
}
}
#ifndef T11_NARROW_LIBRARY
int main(int argc,char **argv){
    assert(argc==3);
    link1033::affineContacts=true;
    edge1033::prepare();sweep::setupBands();sweep::envelopes();
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    narrow1033::run(argv[1],argv[2]);
}
#endif
