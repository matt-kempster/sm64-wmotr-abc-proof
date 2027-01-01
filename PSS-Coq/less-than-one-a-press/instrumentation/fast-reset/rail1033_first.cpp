// First rebound en route to the intermediate landing before rail 1033.
// The only inputs are the static geometry and the earlier launch cover.
#define RAIL1033_LINK_LIBRARY
#include "rail1033_link.cpp"
namespace first1033 {
using namespace link1033;
using Cells=unordered_map<int,Step>;
using Touch=map<pair<int,int>,Step>;
template<class Key,class C> void add(C &out,Key k,Step b){
    if(valid(b))unite(out.try_emplace(k,late::none).first->second,b);
}
void store(Cells &out,Step b){
    crop(b);if(!valid(b))return;
    for(int x=(int(b.x.l)+8192)/side;x<=(int(b.x.h)+8192)/side;x++)
    for(int z=(int(b.z.l)+8192)/side;z<=(int(b.z.h)+8192)/side;z++){
        int a=x*side-8192,c=z*side-8192;
        add(out,x*stride+z,{clip(b.x,{float(a-1),float(a+side)}),b.y,clip(b.z,{float(c-1),float(c+side)})});
    }
}
void probe(Cells& s,int up,int r){
    Cells next;
    for(auto &[k,p]:s)wallPass(p,up,r,[&](Step a){store(next,a);});
    s.swap(next);
}
void advance(Cells& s,Move d,float vy,Touch &land,bool fresh,int bottom){
    probe(s,60,50);probe(s,30,24);
    for(int q=1;q<=4&&!s.empty();q++){
        Cells next;
        for(auto &[k,u]:s)store(next,{u.x+d.x,u.y+vy+I(-.002f,.002f),u.z+d.z});
        s.clear();probe(next,150,50);probe(next,30,50);
        for(auto &[k,p]:next){
            selectFloor(p,[&](Step a,I h,int id,int tile,Step){
                if(a.y.l<=h.h&&(!fresh||ts[id].y>=.9848077f)){
                    Step b=a;b.y=clip(h,a.y+I(0,81));
                    if(b.y.h>=bottom)add(land,make_pair(id,tile),b);
                }
                if(a.y.h>h.l && (vy>0.f||a.y.h>=bottom-82)){
                    a.y.l=max(a.y.l,h.l);add(s,tile,a);
                }
            });
        }
    }
}
void initialize(){
    startYaw=-9716;endYaw=-9581;
    origin={{1330,1623},{-2239,-2221},{-5034,-4886}};
    setup();turns();
}
Cells atStart(){
    Cells s;
    selectFloor(origin,[&](Step b,I,int,int k,Step drop){
        add(s,k,launch1585::cut(b,drop));
    });
    return s;
}

struct Range{
    Step area=late::none;int count=0;set<int> faces;
    void record(int id,Step p){++count;faces.insert(id);unite(area,p);}
    void show(const char *tag,int time){
        if(!count)return;
        printf("%s %d count %d",tag,time,count);area.show();
        printf(" faces");for(auto i:faces)printf(" %d",i);
        puts("");fflush(stdout);
    }
};

struct Route{
    string name;
    int t,f,n,b2,floor,slope,key,turn,q;
    int btime=0,bxy=0,forward=0,post=0;
};
vector<Route> plans;
void readPlans(const char* fname){
    ifstream file(fname);string line;
    if(!getline(file,line)||line.substr(0,35)!="target,t,f,n,floor,tested,reach,lan")
        throw runtime_error("short table");
    while(getline(file,line)){
        auto k=line.find(',');string s=line.substr(k+1);replace(s.begin(),s.end(),',',' ');
        istringstream data(s);int checked,reach;
        Route a;a.name=line.substr(0,k);
        if(!(data>>a.t>>a.f>>a.n>>a.b2>>checked>>reach))throw runtime_error("bad short row");
        if(reach!=2)continue;
        int x,z,lo,hi;
        if(!(data>>a.floor>>a.slope>>x>>z>>lo>>hi>>a.q))throw runtime_error("bad release");
        a.key=(x+8192)/side*stride+(z+8192)/side;a.turn=(lo+26624)/width;
        assert(1<=a.t&&a.t<=13&&a.turn>=0&&a.turn<BINS);
        assert(lo==angles[a.turn].a&&hi==angles[a.turn].b);
        plans.push_back(a);
    }
    assert(plans.size()==235);
}
// Reverse from each saved L tile up to a prospective first rebound.
// The first leg must be able to supply this velocity, time, triangle
// and location. Keep separate counters before and after X/Z checks.
void back(Touch *b){
    for(auto &a:plans){
        if(!cache[a.key].ready)initBlock(a.key);
        Step goal=late::none;
        for(auto &u:cache[a.key].possible)if(u.id==a.floor)unite(goal,u.place);
        assert(valid(goal));
        auto d=angles[a.turn];
        for(int i=1;i<a.t;i++){
            if(b[i].empty())continue;
            Step p=goal;
            p.y=p.y+I(-81,0);
            for(int j=a.t;j>i&&valid(p);j--){
                int r=a.t-j;
                float vy=max(-18.75f,min(9.375f,.5f*i)-(j-1-i));
                int lo=max(startYaw-512-513*j,d.a-513*r),hi=min(endYaw+512+513*j,d.b+513*r);
                if(lo>hi){p=late::none;break;}
                auto v=twin::step(0,{280,303},lo,hi);
                Step group=late::none;
                for(int q=1;q<=4;q++){
                    rewindPass(p,30,1);rewindPass(p,150,1);
                    p.x=p.x-v.x;p.z=p.z-v.z;p.y=p.y-vy+I(-.002f,.002f);
                    crop(p);if(!valid(p))break;
                    if(!r||q==4)unite(group,p);
                }
                p=group;
                if(valid(p)){rewindPass(p,30,0);rewindPass(p,60,1);}
            }
            if(!valid(p))continue;
            bool time=false,xyz=false;
            for(auto &[k,u]:b[i]){
                time|=p.y.meets(u.y);
                xyz|=valid(launch1585::cut(p,u));
            }
            a.btime+=time;a.bxy+=xyz;
        }
    }
}
int focus(int f){return f==1506||f==1509;}
int backup(int f){return f==1503||f==1504;}
long long primary=0,extra=0;
Step shortLanding=late::none,shortPoll=late::none;
set<int> landed[31],selected[31];
void join(Touch &l,int t){
    Range r,can,other;
    for(auto &[k,v]:l){
        r.record(k.first,v);
        if(t<=13)unite(shortLanding,v);
        landed[t].insert(k.first);
        for(auto &a:plans)if(a.t==t&&a.floor==k.first&&a.key==k.second)a.forward++;
        pollBody(v,[&](Step a){
            selectFloor(a,[&](Step u,I,int id,int tile,Step){
                selected[t].insert(id);
                if(t<=13)unite(shortPoll,u);
                if(focus(k.first)||focus(id)){can.record(id,u);++primary;}
                if(backup(k.first)||backup(id)){other.record(id,u);++extra;}
                for(auto &m:plans)if(m.t==t&&m.floor==k.first&&m.key==k.second&&m.slope==id)m.post++;
                // The first flight and its selected body slope agree
                // at this time. Allow all headings in its steering cone.
                auto &root=starts[{k.first,k.second,id,tile}];
                root.mask|=1u<<t;root.id=k.first;root.tile=k.second;root.slope=id;
                unite(root.p,u);
            });
        });
    }
    r.show("L",t);can.show("C",t);other.show("A",t);
}
void finishRows(FILE *out){
    fputs("target,t,f,n,floor,landing,selected,cell_x,cell_z,turn,q,first_height,first_xyz,landing_boxes,post_boxes,alternate_local\n",out);
    int count[2][7]={};
    map<int,int> gaps;
    for(auto &p:plans){
        auto &bucket=rows[p.t];
        auto found=find_if(bucket.begin(),bucket.end(),[&](const link1033::Row &a){
            return a.target==p.name&&a.id==p.b2&&a.f==p.f&&a.n==p.n;
        });
        assert(found!=bucket.end());
        auto &a=*found;auto b=test(a);
        int alt=b.k>=0;
        fprintf(out,"%s,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",p.name.c_str(),
            a.t,a.f,a.n,a.id,p.floor,p.slope,p.key/stride*side-8192,p.key%stride*side-8192,
            angles[p.turn].a,p.q,p.btime,p.bxy,p.forward,p.post,alt);
        auto &c=count[a.measured()];++c[0];c[1]+=p.btime>0;c[2]+=p.bxy>0;
        c[3]+=p.forward>0;c[4]+=p.post>0;c[5]+=alt;
        int margin=INT_MIN;
        for(int j=0;j<BINS;j++)if(bestGain[a.t][j])
            margin=max(margin,bestGain[a.t][j]-link1033::required(a,j,a.measured()?301079:300500));
        c[6]+=margin>=0;
        if(!gaps.count(a.measured()))gaps[a.measured()]=margin;
        else gaps[a.measured()]=max(gaps[a.measured()],margin);
    }
    for(int i:{1,0}){
        auto &d=count[i];printf("%s total %d reverse height %d reverse xyz %d forward tile %d after body %d any local %d any grade %d best margin %d\n",
            i?"Measured":"Broad",d[0],d[1],d[2],d[3],d[4],d[5],d[6],gaps[i]);
    }
}

// The prior local search and this search use different outward hulls.
// Emit one key per old B2 row for an independent intersection check.
void longer(FILE *out){
    fputs("target,t,f,n,floor,local,strict,landing,selected,cell_x,cell_z,turn,q,margin_milli\n",out);
    for(int t=2;t<=30;t++){
        int count[2]={};
        for(auto &a:rows[t]){
            Result b;
            if(!landed[t].empty())b=test(a);
            fprintf(out,"%s,%d,%d,%d,%d,%d,%d",a.target.c_str(),t,a.f,a.n,a.id,int(b.k>=0),int(b.strict));
            if(b.k>=0){
                ++count[a.measured()];
                auto &v=links[b.k];auto &o=origins[v.root];assert(v.gain>=b.need);
                fprintf(out,",%d,%d,%d,%d,%d,%d,%d\n",o.id,o.slope,o.tile/stride*side-8192,
                    o.tile%stride*side-8192,angles[v.turn].a,v.q,v.gain-b.need);
            }else fputs(",,,,,,,\n",out);
        }
        printf("Rechecked %d rows %zu fits %d %d\n",t,rows[t].size(),count[1],count[0]);fflush(stdout);
    }
}
void go(const char *nearTable,const char *shortTable,FILE *out,FILE *all){
    constexpr int bottom=-3000;
    // Above the entry into L, retain 195 units of rise after B1,
    // an 81-unit floor snap, and a full unit of rounding allowance.
    initialize();input();readTable(nearTable);readPlans(shortTable);
    buildIndex();prepareInverse();ax.init(false);az.init(true);
    for(int i=2;i<=30;i++)grade[i]=10500;
    Cells s=atStart();Touch b[31];
    printf("initial %zu L minimum %d\n",s.size(),bottom);
    for(int i=1;i<30&&!s.empty();i++){
        advance(s,chain1033::delta[0][i],-min(18.75f,float(i-1)),b[i],true,bottom-277);
        Range r;
        for(auto &[k,v]:b[i])r.record(k.first,v);
        printf("i %d air %zu\n",i,s.size());r.show("B1",i);fflush(stdout);
    }
    back(b);
    for(int i=1;i<30;i++)if(!b[i].empty()){
        Cells p;for(auto &[k,v]:b[i])add(p,k.second,v);
        printf("after B1 %d\n",i);
        for(int n=1;i+n<=30&&!p.empty();n++){
            float dy=max(-18.75f,min(9.375f,.5f*i)-(n-1));
            Touch l;
            advance(p,chain1033::delta[0][i+n],dy,l,false,bottom);
            join(l,i+n);
        }
    }
    printf("Pairs with 1506 or 1509 %lld, 1503 or 1504 %lld\n",primary,extra);
    for(int i=2;i<=30;i++)if(!landed[i].empty()){
        printf("t=%d landed",i);for(auto t:landed[i])printf(" %d",t);
        printf(" selected");for(auto t:selected[i])printf(" %d",t);puts("");
    }
    printf("Short landing");shortLanding.show();printf("\nShort after body");shortPoll.show();puts("");
    printf("Starting support keys %zu\n",starts.size());fflush(stdout);
    cache.clear();cache.shrink_to_fit();cache.resize(stride*stride);
    generate();
    for(int j=0;j<int(links.size());j++)tree[links[j].turn].list.push_back(j);
    for(auto &b:tree)if(!b.list.empty())b.build(0,b.list.size());
    finishRows(out);
    longer(all);
    assert(!wide);
}
// Follow one release through actual floor selection on every air quarter.
// On both legs the start and end headings restrict each velocity cone.
Touch travel(Step begin,int t,int bounce,int a,int b,int c,int d){
    Cells p;store(p,begin);
    for(int j=1;j<=t&&!p.empty();j++){
        int lo=max(a-513*j,c-513*(t-j)),hi=min(b+513*j,d+513*(t-j));
        if(lo>hi)return {};
        Touch l;
        float vy=max(-18.75f,min(9.375f,.5f*bounce)-(j-1));
        advance(p,motion(lo,hi),vy,l,bounce==0,-3500);
        if(j==t)return l;
    }
    return {};
}
int second(const link1033::Row &a,Step start,int i,Step rail){
    auto yaw=angles[i];
    auto b=travel(start,a.f,0,yaw.a-512,yaw.b+512,a.lo,a.hi);
    auto goal=a.measured()?Step{{691.1456298828125f,691.2503662109375f},-2347.314453125f,
        {-5777.91162109375f,-5777.8544921875f}}:rail;
    int reach=0;
    for(auto &[key,u]:b)if(key.first==a.id){
        Step p=launch1585::cut(u,a.p);
        if(!valid(p))continue;
        reach=1;
        auto end=travel(p,a.n,a.f,a.lo,a.hi,a.measured()?-13872:-14322,a.measured()?-13857:-13298);
        for(auto &[k,v]:end)if(k.first==1033&&valid(launch1585::cut(v,goal)))return 2;
    }
    return reach;
}
// Follow the new earliest local fits to the end of the second slide.
// This pass only revisits first flights lasting 17, 18 or 19 updates.
// No other t survives the previous join at these total durations.
void extend(const char *nearTable,FILE *out,bool filter){
    initialize();input();readTable(nearTable);
    buildIndex();prepareInverse();ax.init(false);az.init(true);
    launch1585::build();
    Step rail=late::none;
    for(auto &u:tiles)if(u.id==1033)unite(rail,u.b);
    assert(valid(rail));
    for(int i=2;i<=30;i++)grade[i]=10500;
    Cells s=atStart();
    for(int i=1;i<19&&!s.empty();i++){
        Touch b;
        advance(s,chain1033::delta[0][i],-float(i-1),b,true,-3277);
        Cells p;
        for(auto &[k,v]:b)add(p,k.second,v);
        if(p.empty())continue;
        for(int j=i+1;j<=19&&!p.empty();j++){
            float dy=max(-18.75f,.5f*i-(j-1-i));
            Touch l;
            advance(p,chain1033::delta[0][j],dy,l,false,-3000);
            if(j>=17)join(l,j);
        }
    }
    generate();
    for(int j=0;j<int(links.size());j++)tree[links[j].turn].list.push_back(j);
    for(auto &b:tree)if(!b.list.empty())b.build(0,b.list.size());
    if(filter)fputs("target,t,f,n,floor,eligible,filtered,bounce,finish,landing,selected,turn,q,need_milli,gain_milli\n",out);
    else fputs("target,t,f,n,floor,tested,reach,landing,slope,cell_x,cell_z,yaw_lo,yaw_hi,q,gain_milli,xmin,xmax,ymin,ymax,zmin,zmax\n",out);
    for(int t=17;t<=19;t++)for(auto &a:rows[t]){
        int limit=a.measured()?26:21;
        if(t+a.f+a.n>limit||test(a).k<0)continue;
        if(!filter){follow(a,out,rail,limit);fflush(out);continue;}
        // Apply only the exclusions checked separately by --directed.
        // At t19 a low landing may still approach from either direction.
        auto p=rewindFlight(a);
        int all=0,kept=0,one=-1,need=0,hits=0,ends=0;
        for(int i=0;i<BINS;i++){
            int g=link1033::required(a,i,a.measured()?301079:300500);
            if(g>bestGain[t][i])continue;
            for(int k:tree[i].list){
                auto &v=links[k];auto &s=origins[v.root];
                if(v.gain<g||!(s.mask&(1u<<t))||!valid(launch1585::cut(p,v.exit)))continue;
                all++;
                if(t<19&&angles[i].a>=-15360)continue;
                if(t==19&&angles[i].a>=-14336&&s.p.y.l>=-2620)continue;
                int extent=second(a,launch1585::cut(p,v.exit),i,rail);
                hits+=extent>0;ends+=extent==2;
                printf("t %d/%d/%d via %d to %d yaw %d quarter %d reach %d\n",
                    t,a.f,a.n,s.id,a.id,angles[i].a,v.q,extent);
                if(!kept++){one=k;need=g;}
            }
        }
        assert(all>0);
        fprintf(out,"%s,%d,%d,%d,%d,%d,%d",a.target.c_str(),t,a.f,a.n,a.id,all,kept);
        fprintf(out,",%d,%d",hits,ends);
        if(one<0)fputs(",,,,,,\n",out);
        else{
            auto &v=links[one];auto &o=origins[v.root];
            fprintf(out,",%d,%d,%d,%d,%d,%d\n",o.id,o.slope,angles[v.turn].a,v.q,need,v.gain);
        }
    }
    assert(!wide);
}
// Check a proposed direction for later examples. Reuse the full first
// contact cover, even if some incoming commands cannot make this turn.
// These rows have at most 26 air movements across both actions.
void directed(){
    initialize();input();
    Cells initial=atStart();Touch b[19];
    for(int i=1;i<=18&&!initial.empty();i++)
        advance(initial,chain1033::delta[0][i],-float(i-1),b[i],true,-3277);
    for(int t=17;t<=19;t++){
        // Use a half-line: a landing with greater yaw is also allowed.
        // The most negative attainable yaw comes from remaining turns.
        for(int low:{-14336,-15360}){
            Move v[20];
            for(int j=1;j<=t;j++){
                int lo=max(startYaw-512-513*j,low-513*(t-j));
                auto m=twin::step(0,{285.8f+.16f*j,297.62f+.16f*j},lo,endYaw+512+513*j);
                v[j]={m.x,m.z};
            }
            Range r;Step high=late::none;
            for(int i=1;i<t;i++){
                Cells p;
                for(auto &[k,u]:b[i])add(p,k.second,u);
                for(int j=i+1;j<=t&&!p.empty();j++){
                    Touch l;
                    advance(p,v[j],max(-18.75f,.5f*i-(j-1-i)),l,false,-3000);
                    if(j==t)for(auto &[k,u]:l){
                        if(u.y.h>=-2620)unite(high,u);
                        r.record(k.first,u);
                    }
                }
            }
            if(t<19)assert(!r.count);
            if(t==19&&low==-14336)assert(!valid(high));
            printf("Arrival %d yaw >= %d possible L boxes %d Y>=-2620",t,low,r.count);
            if(valid(high))high.show();else printf(" none");
            puts("");fflush(stdout);
        }
    }
    assert(!wide);
}
// Repeat each saved final-heading group on its own. Constrain velocity
// by the remaining turn to the selected approach as well as the distance
// from the starting heading. Keep each B1 update separate through L.
void steer(const char *file){
    initialize();input();readPlans(file);
    set<pair<int,int>> groups;
    for(auto &a:plans)groups.emplace(a.t,a.turn);
    int total=0;
    for(auto [t,h]:groups){
        auto d=angles[h];
        Move v[14];
        bool compatible=true;
        for(int j=1;j<=t;j++){
            int r=t-j,lo=max(startYaw-512-513*j,d.a-513*r),hi=min(endYaw+512+513*j,d.b+513*r);
            if(lo>hi){compatible=false;break;}
            auto m=twin::step(0,{280.f,297.62f+.16f*j},lo,hi);
            v[j]={m.x,m.z};
        }
        Step goal=late::none;
        int copies=0;
        for(auto &a:plans)if(a.t==t&&a.turn==h){
            int x=a.key/stride*side-8192,z=a.key%stride*side-8192;
            unite(goal,{{float(x-1),float(x+side)},0,{float(z-1),float(z+side)}});
            ++copies;
        }
        total+=copies;
        printf("t %d yaw %d..%d rows %d ",t,d.a,d.b,copies);
        if(!compatible){puts("out of turn range");continue;}
        Cells air=atStart();
        Step reach=late::none;
        for(int i=1;i<t&&!air.empty();i++){
            Touch b;
            advance(air,v[i],-(i-1),b,true,-3277);
            Cells after;
            for(auto &[k,p]:b)add(after,k.second,p);
            for(int j=i+1;j<=t&&!after.empty();j++){
                Touch l;
                advance(after,v[j],.5f*i-(j-1-i),l,false,-3000);
                if(j==t)for(auto &[k,p]:l)unite(reach,p);
            }
        }
        if(!valid(reach))puts("no L");
        else{
            printf("min Z %.6f, required at most %.0f, gap %.5f\n",reach.z.l,goal.z.h,reach.z.l-goal.z.h);
            assert(reach.z.l>goal.z.h);
        }
        fflush(stdout);
    }
    assert(total==235&&!wide);
}
}
#ifndef RAIL1033_FIRST_LIBRARY
int main(int argc,char **argv){
    if(argc==2&&string(argv[1])=="--directed"){first1033::directed();return 0;}
    if(argc==2){first1033::steer(argv[1]);return 0;}
    if(argc==3||(argc==4&&string(argv[3])=="--filter")){
        FILE *out=fopen(argv[2],"wx");if(!out)return 3;
        first1033::extend(argv[1],out,argc==4);
        return fclose(out)==0?0:4;
    }
    if(argc!=5)return 2;
    FILE *out=fopen(argv[3],"wx");if(!out)return 3;
    FILE *all=fopen(argv[4],"wx");if(!all){fclose(out);return 3;}
    first1033::go(argv[1],argv[2],out,all);
    return fclose(out)==0&&fclose(all)==0?0:4;
}
#endif
