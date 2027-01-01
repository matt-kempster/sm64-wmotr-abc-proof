// Continue only the saved first-takeoff cuboids. This is a necessary
// conditions test, not a controller search. No assumptions on the actual
// landing time, bounce time or presence of a rebound before a landing.
#define T11_NARROW_LIBRARY
#include "t11_narrow.cpp"

namespace census {
using namespace sweep;
using narrow1033::Arc;
using Places=map<int,Step>;
constexpr int face=-13863;
constexpr float y=-2348.819091796875f;
bool patch(Step p){
    return p.x.meets({680.3255615234375f,680.3568115234375f})&&
        p.y.meets(y)&&p.z.meets({-5775.45703125f,-5775.39453125f});
}
struct Saved {
    int i,f,n,tiles;
    Group g;
    Places cells;
};
vector<Saved> input(const char *file){
    ifstream in(file);assert(in);
    vector<Saved> result;
    char mode;int last=-1;
    while(in>>mode){
        Saved a;int l,h,cap,count,distinct,mask,size;
        assert(mode=='g');
        in>>a.i>>a.f>>l>>h>>cap>>count>>distinct>>a.n>>mask>>a.g.a>>a.g.b>>a.g.u>>size;
        assert(in&&a.i>last&&size>=0&&bool(size)==bool(a.n));
        last=a.i;
        if(!size)continue;
        assert(l<=a.g.a&&h>=a.g.b&&a.g.a<=a.g.b&&cap>=a.g.u&&a.n<=count&&mask>0);
        a.tiles=size;
        for(int j=0;j<size;j++){
            Step p=late::none;int k;
            in>>mode>>k>>p.x.l>>p.x.h>>p.y.l>>p.y.h>>p.z.l>>p.z.h;
            assert(in&&mode=='c'&&k>=0&&k<1024*1024&&valid(p));
            static_assert(side>=16&&side%16==0);
            add(a.cells,(k/1024/(side/16))*stride+k%1024/(side/16),p);
            unite(a.g.area,p);
        }
        result.push_back(move(a));
    }
    assert(in.eof()&&!result.empty());
    return result;
}

// A short turn across signed zero or the signed cut is still short.
// Headings may be unwrapped across either end of the signed range.
int distanceTo(int lo,int hi,int goal){
    int d=65536;
    for(int m=-2;m<=2;m++)
        d=min(d,gap(lo,hi,goal+65536*m,goal+65536*m));
    return d;
}
int cost(const Group &g,int total,bool middle){
    int k=max(0,distanceTo(g.a,g.b,face)-(middle?1024:512));
    return g.u+payoff(total,k)+(middle?10500:0);
}
bool hard(int wall,const Arc &a){
    return wall>0&&distanceTo(a.low,a.high,ts[wall].ang)>24576;
}
Arc arc(const Group &g,int i,int n,bool middle,int goal){
    Arc a;
    int lo=g.a-512-513*i,hi=g.b+512+513*i;
    for(int b=lo&~15;b<=hi;b+=16){
        int l=max(lo,b),h=min(hi,b+15);
        int before=max(0,gap(g.a,g.b,l,h)-512);
        int after=max(0,distanceTo(l,h,face)-(middle?512:0));
        int upper=g.u+payoff(i,before);
        int lower=goal-payoff(n-i,after)-(middle?10500:0);
        if(upper>=lower)a.admit(b,l,h,upper,lower);
    }
    return a;
}
int endTime(float height){
    for(int t=30;t>0;t--)if(height+reach[t].h>=y)return t;
    return 0;
}
// Project a whole arrival heading band through the intermediate slide.
// This follows link1033::slide with the remaining air budget instead
// of the earlier +300.500 test and +285 lower speed.
Arrival slidePlan(const Group &g,int t,int m,int id,int goal,int low,int high){
    Arrival r;
    int a=max(low,g.a-512-t*513),b=min(high,g.b+512+t*513);
    const auto &s=ts[id];
    float force=10.f*sqrtf(s.x*s.x+s.z*s.z),sx=sn(s.ang),sz=cs(s.ang);
    for(int l=a&~255;l<=b;l+=256){
        int h=l+255;
        int before=max(0,gap(g.a,g.b,l,h)-512);
        int after=max(0,distanceTo(l,h,face)-512);
        int v=g.u+payoff(t,before);
        int w=payoff(m,after);
        if(v+w+10500<goal)continue;
        I x=late::empty,z=late::empty;
        for(int j=l;j<=h;j+=16){x=hull(x,sn(j));z=hull(z,cs(j));}
        double dot=(x*sx+z*sz).h;
        // Below the old +239 premise grant the complete slope force.
        double gain=goal-w-10500<239100 ? double(force) :
            min(double(force),max(0.,double(force)*(dot+.111))+double(force)*force/450);
        int cap=v+250+int(ceil(gain*1000));
        if(cap+w<goal)continue;
        float bottom=(goal-w-10500)*.001f-.01f,top=v*.001f+.01f;
        x=slack(scale(x,bottom,top),.004f);
        z=slack(scale(z,bottom,top),.004f);
        x=x+scale(z,-.05001f,.05001f);
        z=z-scale(x,-.05001f,.05001f);
        auto component=[&](I d,float k){
            return scale(slack(scale(d,.99f,1.01f)+scale(I(force*k),.49f,1.f),.01f),.85f,1.f)*.25f;
        };
        r.x=hull(r.x,component(x,sx));r.z=hull(r.z,component(z,sz));
        r.low=min(r.low,l);r.high=max(r.high,h);r.peak=max(r.peak,cap);
    }
    return r;
}

struct Report {
    bool direct=false,two=false,landing=false,near=false,remote=false;
    long long hits[3]={};
    int db=0,dn=0,tn=0,tb=0,te=0;
};
struct Launch {
    Group g;
    Places parts;
    void keep(const Arrival &a,Step u,int k){
        g.a=min(g.a,a.low);g.b=max(g.b,a.high);g.u=max(g.u,a.peak);
        unite(g.area,u);add(parts,k,u);
    }
};

// Landing and takeoff at the middle of a two-flight continuation.
// Body pushes can change the selected support, even to a remote slope.
void relaunch(const Group &g,int t,const Places &land,int goal,int left,int right,
              Launch &out,Report &r){
    using Key=pair<int,int>;
    map<Key,Step> post;
    for(auto &[k,p]:land)pollBody(p,[&](Step b){
        selectFloor(b,[&](Step a,I,int id,int j,Step){add(post,Key(id,j),a);});
    });
    map<Key,Arrival> plans;
    // Pool positions with the same takeoff plan, current support and
    // tile. No need to re-walk the same tile for each starting tile.
    map<tuple<int,int,int>,map<Key,Step>> launches;
    for(auto &[key,u]:post){
        int id=key.first,m=endTime(u.y.h+238);
        if(!m)continue;
        auto [at,newPlan]=plans.try_emplace(Key(id,m));
        auto &v=at->second;
        if(newPlan)v=slidePlan(g,t,m,id,goal,left,right);
        if(!v.ok())continue;
        I floor=late::empty;
        for(auto &f:cache[key.second].possible)if(f.id==id)floor=hull(floor,f.place.y);
        assert(floor.l<=floor.h);
        int flags=(u.y.l<=floor.h+100.f?1:0)|(u.y.h>floor.l+100.f?2:0);
        add(launches[make_tuple(id,m,flags)],key,u);
    }
    for(auto &[label,cur]:launches){
        auto [id,m,flags]=label;
        const auto &v=plans.at(Key(id,m));
        for(int q=1;q<=4&&!cur.empty();q++){
            map<Key,Step> next;
            for(auto &[j,b]:cur){
                float norm=ts[j.first].y;
                Step p{b.x+slack(v.x*norm,.002f),b.y,b.z+slack(v.z*norm,.002f)};
                wallPass(p,30,24,[&](Step a){wallPass(a,60,50,[&](Step w){
                    selectFloor(w,[&](Step c,I h,int id2,int k,Step drop){
                        if(c.y.h>h.l+100.f){
                            Step d=launch1585::cut(c,drop);
                            if(valid(d)){
                                int n=endTime(d.y.h);
                                int turn=max(0,distanceTo(v.low,v.high,face)-512);
                                if(n&&v.peak+payoff(n,turn)>=goal){
                                    out.keep(v,d,k);
                                    r.near|=bool(flags&1);
                                    r.remote|=bool(flags&2);
                                }
                            }
                        }
                        if(q==4||c.y.l>h.h+100.f)return;
                        c.y=clip(h,c.y+I(-100.01f,79.01f));
                        if(c.y.h+80*(3-q)+166>=y)add(next,Key(id2,k),c);
                    });
                });});
            }
            cur.swap(next);
        }
    }
}

// Keep already-hit quarters in a separate field through this movement.
// A landing later in the same update takes priority over a wall hit.
// No such branch can enter the next update without having landed.
struct Engine {
    Field s,tmp,p,hit,alt;
    int goal;bool walls;
    vector<Places> lands=vector<Places>(31);
    template<class F> void advance(Field &src,const Arc &a,float vy,int bottom,long long &count,F land){
        if(a.high<a.low){src.clear();return;}
        auto v=a.velocity();
        probeField(src,tmp,60,50);probeField(src,tmp,30,24);
        hit.clear();
        for(int q=1;q<=4&&(!src.ids.empty()||!hit.ids.empty());q++){
            tmp.clear();alt.clear();
            for(Field *f:{&src,&hit})for(int i:f->ids){
                auto &b=f->p[i];
                Step w{b.x+v.x,b.y+vy+I(-.002f,.002f),b.z+v.z};
                narrow1033::probeWall(w,150,[&](Step c,int upper){
                    narrow1033::probeWall(c,30,[&](Step d,int lower){
                        bool hardNow=hard(upper?upper:lower,a);
                        if(hardNow)count++;
                        bool interrupted=walls&&(f==&hit||hardNow);
                        selectFloor(d,[&](Step z,I h,int id,int k,Step){
                            if(z.y.l<=h.h&&h.h>=bottom){
                                Step j=z;j.y=clip(h,z.y+I(0,81));
                                if(valid(j))land(j,id,k);
                            }
                            if(z.y.h<=h.l||(vy<=0&&z.y.h<bottom-82))return;
                            z.y.l=max(z.y.l,h.l);
                            if(!interrupted)tmp.addCell(k,z);
                            else if(q<4)alt.addCell(k,z);
                        });
                    });
                });
            }
            src.swap(tmp);hit.swap(alt);
        }
    }
    // phase 0 = direct. 1 = first of two. 2 = final leg after re-launch.
    bool fly(const Group &g,const Places &src,int phase,Report &r){
        int n=0,cap=0;
        bool mid=phase==1;
        for(int t=1;t<=30;t++){
            float yMax=g.area.y.h+reach[t].h;
            if(!mid&&yMax<y)continue;
            int later=mid?endTime(yMax+238):0;
            if(mid&&!later)continue;
            if(cost(g,t+later,mid)<goal)continue;
            cap=t;n=max(n,t+later);
        }
        if(!n)return false;
        vector<Arc> ranges(cap+1);
        for(int t=1;t<=cap;t++)ranges[t]=arc(g,t,n,mid,goal);
        s.clear();
        for(auto &[k,b]:src)s.addCell(k,b);
        bool found=false;
        auto finish=[&](int f,int t,Step u,int id,int k){
            if(mid){
                int later=endTime(u.y.h+238);
                if(!later||cost(g,t+later,true)<goal)return;
                r.landing=true;add(lands[t],k,u);
            }else if(!found&&id==1033&&patch(u)&&cost(g,t,false)>=goal){
                found=true;
                if(!phase){r.direct=true;r.db=f;r.dn=t;}
                else{r.two=true;r.tb=f;r.te=t;}
            }
        };
        for(int f=1;f<=cap&&!s.ids.empty();f++){
            p.clear();
            advance(s,ranges[f],dy(0,f),mid?-3050:-2640,r.hits[phase],
                    [&](Step u,int id,int k){
                // A fresh airborne slide with negative vertical speed
                // bounces on sufficiently flat support. Grant both
                // possibilities at the threshold and on update one.
                if(ts[id].y<=.9848078f||f==1)finish(0,f,u,id,k);
                if(f<cap&&ts[id].y>=.9848077f)p.addCell(k,u);
            });
            if(found)return true;
            for(int t=f+1;t<=cap&&!p.ids.empty();t++){
                advance(p,ranges[t],dy(f,t-f),mid?-2765:-2350,r.hits[phase],
                        [&](Step u,int id,int k){finish(f,t,u,id,k);});
                if(found)return true;
            }
        }
        return r.landing&&mid;
    }
    Report inspect(const Saved &a,int split){
        Report r;
        fly(a.g,a.cells,0,r);
        for(auto &v:lands)v.clear();
        if(!fly(a.g,a.cells,1,r))return r;
        Launch d;
        for(int t=1;t<=30;t++)if(!lands[t].empty()){
            int lo=a.g.a-512-t*513,hi=a.g.b+512+t*513;
            if(!split)relaunch(a.g,t,lands[t],goal,lo,hi,d,r);
            else for(int l=lo;l<=hi;l+=split){
                Launch part;
                relaunch(a.g,t,lands[t],goal,l,min(l+split-1,hi),part,r);
                if(!part.parts.empty()&&fly(part.g,part.parts,2,r)){r.tn=t;return r;}
            }
        }
        if(!d.parts.empty())fly(d.g,d.parts,2,r);
        return r;
    }
};
void run(const vector<Saved> &all,int goal,int split,int walls,const char* path,int lo,int hi){
    Engine e;e.goal=goal;e.walls=walls;
    FILE *out=fopen(path,"wx");assert(out);
    fprintf(out,"group,floor,entries,tiles,goal,direct,two,firstLanding,near,remote,hardDirect,hardFirst,hardSecond,directB,directN,twoN,twoB,twoEnd\n");
    int d=0,b=0,n=0;
    for(auto &a:all){
        if(a.i<lo||a.i>=hi)continue;
        auto r=e.inspect(a,split);
        fprintf(out,"%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%lld,%lld,%lld,%d,%d,%d,%d,%d\n",
                a.i,a.f,a.n,a.tiles,goal,r.direct,r.two,r.landing,r.near,r.remote,
                r.hits[0],r.hits[1],r.hits[2],r.db,r.dn,r.tn,r.tb,r.te);
        assert(!ferror(out));fflush(out);
        d+=r.direct;b+=r.two;n++;
        printf("group %d direct %d middle %d near %d remote %d second %d\n",a.i,r.direct,r.landing,r.near,r.remote,r.two);
        fflush(stdout);
    }
    assert(fclose(out)==0&&wide==0);
    printf("total %d direct %d two %d optional %lld\n",n,d,b,optionalLists);
}
}
#ifndef FLIGHT_CENSUS_LIBRARY
int main(int argc,char**argv){
    assert(argc==6||argc==8);
    int goal=atoi(argv[3]),split=atoi(argv[4]),walls=atoi(argv[5]);
    assert(goal>=246000&&goal<=310000&&split>=0&&(walls==0||walls==1));
    link1033::affineContacts=true;
    edge1033::prepare();sweep::setupBands();
    for(int n=1;n<=30;n++){
        sweep::reach[n]=hull(sweep::reach[n],sweep::shift(0,n));
        assert(sweep::reach[n].h<=166);
    }
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    census::run(census::input(argv[1]),goal,split,walls,argv[2],
                argc==8?atoi(argv[6]):0,argc==8?atoi(argv[7]):INT_MAX);
}
#endif
