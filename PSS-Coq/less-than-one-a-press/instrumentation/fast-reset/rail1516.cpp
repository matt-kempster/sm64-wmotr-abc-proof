// Re-launch from the early intermediate landings on the way to 1033.
// All inputs are outer regions. No single point is chosen as a game state.
#define RAIL1033_FIRST_LIBRARY
#include "rail1033_first.cpp"
namespace again {
using namespace first1033;
constexpr int last=13,limit=30;
map<Root,Start> byTime[limit+1];
float quarter(int bounce,int j);

// Forward the supporting triangle with its position on every quarter.
// Do not allow the vertical velocity of an earlier flight into a relaunch.
void ground(){
    input();links.clear();origins.clear();
    for(auto &[key,par]:starts)origins.push_back(par);
    for(int j=0;j<int(origins.size());j++){
        auto &a=origins[j];
        for(int i=0;i<BINS;i++){
            auto v=slide(a.slope,angles[i]);
            int gain=v.cap-303000;
            bool viable=false;
            for(int t=2;t<=last;t++)if((a.mask&(1u<<t))&&topBefore[t][i]+gain+4800>=300500)viable=true;
            if(!viable)continue;
            first1033::Touch p;
            add(p,make_pair(a.slope,0),a.p);
            for(int q=1;q<=4&&!p.empty();q++){
                Cells landing;
                first1033::Touch next;
                for(auto &[k,w]:p){
                    float norm=ts[k.first].y;
                    Step d{w.x+slack(v.x*norm,.002f),w.y,w.z+slack(v.z*norm,.002f)};
                    wallPass(d,30,24,[&](Step c){
                        wallPass(c,60,50,[&](Step u){
                            selectFloor(u,[&](Step s,I h,int id,int tile,Step drop){
                                if(s.y.h>h.l+100.f)add(landing,tile,launch1585::cut(s,drop));
                                if(q==4||s.y.l>h.h+100.f)return;
                                s.y=clip(h,s.y+I(-100.01f,79.01f));
                                add(next,make_pair(id,tile),s);
                            });
                        });
                    });
                }
                for(auto &[k,b]:landing)links.push_back({j,i,q,gain,b});
                p.swap(next);
            }
        }
    }
    printf("Landing keys %zu links %zu wide %lld\n",origins.size(),links.size(),wide);
}
void initial(){
    initialize();
    Cells s=atStart();
    for(int i=1;i<limit&&!s.empty();i++){
        first1033::Touch b;
        advance(s,chain1033::delta[0][i],quarter(0,i),b,true,-3277);
        if(!b.empty())printf("B1 %d cells %zu\n",i,b.size());
        if(b.empty())continue;
        // Keep the yaw at a late first rebound. Otherwise one quarter
        // can borrow eastward movement from one approach and movement
        // toward decreasing Z from a different one thousands of yaw units away.
        int lo=startYaw-512-513*i,hi=endYaw+512+513*i;
        int width=i>last?4096:65536;
        for(int a=lo;a<=hi;a+=width){
            int z=min(a+width-1,hi);
            Cells p;
            for(auto &[k,v]:b)add(p,k.second,v);
            for(int j=i+1;j<=limit&&!p.empty();j++){
                first1033::Touch l;
                auto d=twin::step(0,{280,303},a-513*(j-i),z+513*(j-i));
                advance(p,{d.x,d.z},quarter(i,j-i),l,false,-3000);
                starts.swap(byTime[j]);join(l,j);starts.swap(byTime[j]);
            }
        }
    }
}
int turning[61][22401];
int income(int n,int distance){
    if(distance>n*513)return -1000000;
    assert(distance<=22400);
    int &v=turning[n][distance];
    if(!v)v=spend(n,distance);
    return v;
}
struct Goal{
    int lo,hi,minSpeed;
    I y;
};
const Goal exact={-13872,-13857,301079,{-2347.32f,-2347.31f}};
const Goal whole={-14322,-13298,300500,{-2358,-2266}};
struct Band{
    Step p=late::none; int count=0;
    set<int> ids;
    void see(first1033::Touch &s){
        for(auto &[k,u]:s){unite(p,u);++count;ids.insert(k.first);}
    }
    void show(){
        printf(" %d",count);
        if(count){p.show();printf(" floors");for(int i:ids)printf(" %d",i);}
        puts("");fflush(stdout);
    }
};
// Nominal vertical motion. advance pads each quarter by .002.
float quarter(int bounce,int j){return max(-18.75f,min(9.375f,.5f*bounce)-(j-1));}
I reachY(int f,int n){
    I y(0);
    for(int j=1;j<=n;j++){
        float dy=quarter(f,j);
        y=y+I(min(4*dy,(j==n?1:4)*dy),max(4*dy,(j==n?1:4)*dy));
    }
    return y;
}

// The i-th air update after the re-launch. We may pad either air
// segment with forward-only ticks in this upper bound.
struct Course{
    int t=0,gain=0,count=0;
    Cells air;
    Step release=late::none;
    void addLink(const Link &v,int j){
        store(air,v.exit);unite(release,v.exit);
        t=max(t,j);gain=max(gain,v.gain);++count;
    }
    int ceiling(int m,const Goal &g)const{
        int k=max(0,gap(startYaw,endYaw,g.lo,g.hi)-1024);
        return 297616+gain+income(t+m,k);
    }
    int least(const Goal &g)const{
        for(int m=2;m<=30;m++)if(ceiling(m,g)>=g.minSpeed)return m;
        return 31;
    }
    Move velocity(int i,int m,const Goal &g)const{
        int lo=32000,hi=-32000;
        for(int a=g.lo-513*(m-i);a<=g.hi+513*(m-i);a++){
            int before=max(0,gap(startYaw,endYaw,a,a)-1024),after=gap(a,a,g.lo,g.hi);
            int top=297616+gain+income(t+i,before)+income(m-i,after);
            if(top>=g.minSpeed){lo=min(lo,a);hi=max(hi,a);}
        }
        if(lo>hi)return {late::empty,late::empty};
        auto d=twin::step(0,{295,304},lo,hi);
        return {d.x,d.z};
    }
};
// Rebound through update f and landing n movements later. For each
// contact try every allowed landing time, including the final snap.
int longest(const first1033::Touch &b,int f,const Goal &g,int m){
    for(int n=m-f;n>=1;n--){
        I level=g.y-reachY(f,n)+I(-81.3f,.3f);
        for(auto &[k,u]:b)if(u.y.meets(level))return n;
    }
    return 0;
}
void fullCourse(const Course &w,int group){
    if(!w.count)return;
    int full=w.least(whole),tight=w.least(exact);
    printf("Course %d: %d links t = %d G <= %d m >= %d or %d",group,w.count,w.t,w.gain,full,tight);
    w.release.show();puts("");fflush(stdout);
    // At most 5 first air ticks in these groups, and <= 0.256 gain on
    // the ground. 297.616 + 35 * .16 + .256 <= 304. The other end
    // allows more than .16 * 30 loss in rewinding the target speed.
    assert(w.t<=5&&w.gain<=256);
    int m=30;
    while(m>=full){
        int cap=0,meas=0;
        Cells air=w.air;
        for(int f=1;f<m&&!air.empty();f++){
            auto d=w.velocity(f,m,whole);
            if(d.x.l>d.x.h)break;
            first1033::Touch b;
            advance(air,d,quarter(0,f),b,true,-2636);
            if(b.empty())continue;
            Band s;s.see(b);
            int n=longest(b,f,whole,m),r=longest(b,f,exact,m);
            printf("B2 %d z>=%.2f wide n<=%d measured n<=%d",f,d.z.l,n,r);s.show();
            if(n)cap=max(cap,f+n);
            if(r)meas=max(meas,f+r);
        }
        printf("Round %d -> %d measured %d wide fallbacks %lld\n",m,cap,meas,wide);fflush(stdout);
        if(cap>=m)throw runtime_error("timing overlap remains");
        m=cap;
    }
}

// Propagate the last releases toward a renewed bounce. Here the
// velocity is limited only by the need to reach the final heading.
// At most 30*.16 can be added after release, and at most 10.5 on
// the ground between flights, so [295,318] covers this air action.
void lateBounce(Cells p){
    int count=0;
    for(int f=1;f<30&&!p.empty();f++){
        int k=513*(30-f);
        auto d=twin::step(0,{295,318},whole.lo-k,whole.hi+k);
        first1033::Touch b;
        advance(p,{d.x,d.z},quarter(0,f),b,true,-2636);
        int n=longest(b,f,whole,30);
        count+=n>0;
        Band s;s.see(b);
        printf("Late rebound %d air %zu longest %d",f,p.size(),n);s.show();
    }
    printf("Late viable bounce times %d\n",count);
}
// Bound all late slides together. Union the input cells across all
// landing times, then grant independent component choices each quarter.
// 303, two 5% component updates, a 1.01 factor and slope <=10
// give less than 86 units per component per ground quarter.
// Even with both floor snaps the new flight gains less than 166
// vertically. Allow three additional supported rises of 79.01.
void lateSlides(){
    Cells releases;
    constexpr int east=86;
    Cells s;
    for(int t=last+1;t<=limit;t++)for(auto &[k,v]:byTime[t]){
        if(v.p.y.h>=-2765)store(s,v.p);
    }
    for(int q=1;q<=4;q++){
        Cells moved,next;
        Step prior=late::none,depart=late::none;
        set<int> ids;
        for(auto &[k,u]:s){
            unite(prior,u);
            store(moved,{u.x+I(-86,float(east)),u.y,u.z+I(-86,86)});
        }
        probe(moved,30,24);probe(moved,60,50);
        for(auto &[k,w]:moved){
            selectFloor(w,[&](Step a,I h,int id,int tile,Step drop){
                if(a.y.h>h.l+100.f){
                    Step b=launch1585::cut(a,drop);
                    if(valid(b)){
                        unite(depart,b);
                        if(b.y.h>=-2524){ids.insert(id);store(releases,b);}
                    }
                }
                if(q==4||a.y.l>h.h+100.f)return;
                a.y=clip(h,a.y+I(-100.01f,79.01f));
                add(next,tile,a);
            });
        }
        printf("Late east %d q %d cells %zu",east,q,s.size());prior.show();
        printf(" departure");if(valid(depart))depart.show();
        for(int id:ids)printf(" %d",id);
        puts("");fflush(stdout);
        s.swap(next);
    }
    lateBounce(releases);
}
void check(){
    for(int t=2;t<=last;t++){
        if(byTime[t].empty())continue;
        starts.swap(byTime[t]);ground();starts.clear();
        Course a,b;
        for(auto &v:links){
            auto &s=origins[v.root];
            assert(s.mask==(1u<<t));
            assert((s.id==1516||s.id==1514)&&(s.slope==1516||s.slope==1514));
            if(topBefore[t][v.turn]+v.gain+4800<300500)continue;
            (s.id==1516||s.slope==1516?a:b).addLink(v,t);
        }
        fullCourse(a,1516);fullCourse(b,1514);
    }
    // Also check the later landings and the support after the body
    // pushes. They need not be near the original ground departure.
    for(int t=last+1;t<=limit;t++){
        size_t via=0;
        set<int> ids;
        for(auto &[k,v]:byTime[t]){
            ids.insert(v.id);ids.insert(v.slope);
            via+=v.id==1516||v.slope==1516;
        }
        printf("Later %d keys %zu via1516 %zu floors",t,byTime[t].size(),via);
        for(int id:ids)printf(" %d",id);
        puts("");
    }
}
}
int main(){
    link1033::affineContacts=true;
    again::initial();
    again::check();
    again::lateSlides();
    printf("Done wide fallbacks %lld\n",link1033::wide);
}
