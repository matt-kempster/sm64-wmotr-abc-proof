// Can the last 30 airborne butt-slide updates deliver one of the surviving
// pre-body freefall boxes? Static calculator only. See docs/t11-precursor.md.
#define T11_FALL_LIBRARY
#include "t11_fall.cpp"
namespace precursor {
using namespace fall1033;
using twin::Test;

// Any boundary 0..9 movements before the transfer is either within 30
// movements of the launch or follows a successful expired-timer poll.
constexpr int nmax=34;
constexpr int limit=9;
constexpr float wall=10550.f;
using Key=tuple<int,int,int,int>; // 8 times vertical speed, n, q, depth
const char* head="vy,n,q,depth,box,xlo,xhi,ylo,yhi,zlo,zhi";
map<Key,V> read(const string& file){
    ifstream f(file);string row;
    assert(f&&getline(f,row)&&row==head);
    map<Key,V> out;
    while(getline(f,row)){
        replace(row.begin(),row.end(),',',' ');
        istringstream in(row);
        Step p=none;float v;int n,q,d,j;
        assert(in>>v>>n>>q>>d>>j>>p.x.l>>p.x.h>>p.y.l>>p.y.h>>p.z.l>>p.z.h);
        assert(valid(p)&&1<=n&&n<=nmax&&1<=q&&q<=4);
        assert(8*v==int(8*v)&&v>=-75&&v<=37.5f);
        assert(p.y.l>=-2650&&p.y.h<=225);
        insert(out[{int(8*v),n,q,d}],p);
    }
    assert(!out.empty());return out;
}

// For each completed slide movement r counted backwards from the switch,
// overapproximate speed and heading. The final slide movement already has
// the switch heading. The freefall movements after it permit no turn.
Vec slide(const Test &target,int n,int r){
    return step(r,target.speed+I(-.16f,2.86f)*float(n)+I(-.002f,.002f),target.a0,target.a1);
}
void certify(){
    for(float radius:{50.f,24.f})Barrier{radius,wall}.check(-3200,3500);
    double support=-1e8;
    for(auto t:tiles)if(t.b.y.meets({-3700,3500}))
        support=max(support,2.*t.b.x.h-t.b.z.l);
    assert(support<wall);
    // Stay in this height band even after granting a full +37.5 ascent,
    // a snap up to 79.02 and 39 full movements at the terminal fall rate.
    assert(-2650-195-80-1>-3200&&225+(30+limit)*75+1+150<3500);
    // 130 units per axis on the final ground quarter covers all headings.
    assert(269+2.86*(30+limit+nmax)+1<512&&512*.25+1<130);
    printf("live tile P <= %.6f\n",support);
    for(int k=0;k<=limit;k++){
        double dp=0,least=1e8,shorten=0,ground=1e8;
        for(int r=k;r<k+30;r++){
            // Keep the same speed and same yaw in both components.
            double g=1e8;
            for(int a=(goal.a0-513*r)&~15;a<=goal.a1+513*r;a+=16){
                double c=double(cs(a))-2.*sn(a);
                for(double v:{267.-.16*(r+nmax),270.+2.86*(r+nmax)})
                    g=min(g,.25*v*c-.01);
            }
            for(int q=1;q<=4;q++){
                // A single rebound can omit up to three earlier quarters.
                // For a prefix ending midway through this movement it
                // can omit at most q-1 of those q. Include every prefix
                // in case the last correction was mid-movement.
                double need=dp+q*g-max(shorten,(q-1)*g);
                least=min(least,need);
                if(q==4&&r>=29)ground=min(ground,need);
            }
            shorten=max(shorten,3*g);dp+=4*g;
        }
        // After the most recent correction, P cannot increase above
        // wall. If no correction occurred, the previous unexpired launch
        // only grants wall + 3*130. If the previous poll was expired,
        // it required a live support after body pushes.
        assert(least>0&&ground>390);
        // trim() is also applied within each of the nine predecessor
        // movements. Any interval after its earlier frame boundary
        // inherits the same cap, because the cost of a quarter there is
        // positive and a contact can set P to at most the same limit.
        if(k<limit){
            auto d=slide(goal,nmax,k);
            assert(d.z.l-2.*d.x.h>0);
        }
        printf("cut %d reverse P gain any prefix >= %.6f, to ground >= %.6f\n",k,least,ground);
    }
}

// All ordinary clocks, grouping only paths with the same vertical speed
// at handoff and the same rebound location in the last nine movements.
// Earlier rebounds cannot shorten any of those movements. For each group
// use the hull of the velocity choices on each movement and grant the
// youngest compatible age (fewest mandatory nearby-floor polls).
struct Profile {
    int age=1000;
    vector<I> vy=vector<I>(limit,late::empty);
};
using Profiles=map<int,map<int,Profile>>;
Profiles profiles(bool release){
    Profiles p;
    for(int j=0;j<=30;j++){
        // j=0 represents no rebound. j=30 grants younger ages to all
        // rebounds on or after movement 30. Gravity saturated at 19.
        int lift=min(4*j,75)*4;
        for(int drop=-1;drop<(release?5:0);drop++){
            if(drop>=0&&lift-32*drop<=160)continue;
            int v=lift;
            int y[41]={};
            for(int k=0;k<=40;k++){
                if(j+k>=30&&drop<k){
                    auto &b=p[v][min(k,limit)];
                    b.age=min(b.age,j+k);
                    for(int r=0;r<limit;r++){
                        // Rebound movement j uses pre-gravity velocity,
                        // movement j+1 starts with lift.
                        int a=k>r?y[k-1-r]:max(-600,-32*(j+k-r-1));
                        b.vy[r]=hull(b.vy[r],I(a*.125f));
                    }
                }
                y[k]=v;v=k==drop?v/4:max(-600,v-32);
            }
            // Beyond 40 even all nine preceding movements are terminal.
            for(int k=31;k<=40;k++)assert(y[k]==-600);
        }
    }
    assert(p.size()==(release?198:61));return p;
}

// A pre-body box is the last corrected air quarter of the slide. At a
// genuine first rebound the snapped floor itself must belong to it.
V rebound(const V& v){
    V out;
    for(auto p:v){
        Step have=none;
        for(const auto& t:tiles)if(ts[t.id].y>=.9848077f){
            Step b=cut(p,t.b);if(valid(b))unite(have,b);
        }
        insert(out,have);
    }
    return out;
}
void trim(V& v){
    V keep;
    for(auto p:v)if(axis(p)<=wall){
        p.x.h=min(p.x.h,.5f*(wall+p.z.h)+.01f);
        p.z.l=max(p.z.l,2.f*p.x.l-wall-.01f);
        insert(keep,p);
    }
    if(keep.size()>24)keep={hull(keep)};
    v.swap(keep);
}
V previous(const V& v,int n,int r,int b,const Profile& pr,bool wide,const Test& target=goal,bool explain=false){
    constexpr float tol=4.f;
    auto dir=slide(target,n,r);
    I dy=pr.vy[r]*.25f;
    bool bounce=r==b;
    V start=v,done;
    if(explain)printf(" %d %zu to reverse%s",r+1,v.size(),bounce?" at bounce":"");
    if(bounce){
        start=rebound(v);
        if(explain&&start.empty())printf(" no bounce support");
        for(auto &p:start)p.y=p.y-I(0,79.02f);
    }
    for(int q=1;q<=4&&!start.empty();q++){
        // A head-on contact can be overwritten by a subsequent landing
        // on the same movement. Grant every such hit on rebound.
        auto t=(wide||bounce)?full(full(start,30,50,tol,0,0),150,50,tol,0,0)
                    :twin::air(start,4,r+1,target.a0-513*r,target.a1+513*r);
        if(explain&&t.empty())printf(" no wall predecessor q-%d",q);
        start.clear();
        for(auto p:t){
            p.x=p.x-dir.x;p.z=p.z-dir.z;p.y=p.y-dy+I(-.002f,.002f);
            crop(p);if(!valid(p))continue;
            if(bounce||q==4){
                auto a=p;
                if(pr.age-r<=30||alt::nearby(a))insert(done,a);
            }
            if(q<4&&(wide||freeAir(p)))insert(start,p);
        }
        if(explain&&start.empty()&&q<4&&!t.empty())printf(" no air space q-%d",q);
        if(explain&&!start.empty()){
            double m=1e20;for(auto p:start)m=min(m,axis(p));
            if(m>wall)printf(" q-%d P>=%.6f",q,m);
        }
        if(&target==&goal)trim(start);
        if(start.size()>24)start={hull(start)};
    }
    V out;
    if(explain&&done.empty())printf(" no full move");
    auto raw=wide?full(full(done,30,24,tol,0,0),60,50,tol,0,0)
                 :airprobe::invert(airprobe::invert(done,30,24,false,0,0,false,tol),
                                   60,50,false,0,0,false,tol);
    for(auto p:raw){
        if(wide||r+1==b||freeAir(p))insert(out,p);
    }
    if(explain&&!done.empty()){
        double m=1e20;for(auto p:out)m=min(m,axis(p));
        printf(" body candidates %zu free %zu",raw.size(),out.size());
        if(!out.empty())printf(" P>=%.6f",m);
    }
    if(&target==&goal)trim(out);
    if(explain)puts("");
    return out;
}
void explain(const string& source,const string& result){
    auto p=profiles(true);
    auto rows=read(source);
    ifstream f(result);string row;
    assert(f&&getline(f,row));
    while(getline(f,row)){
        replace(row.begin(),row.end(),',',' ');
        istringstream in(row);
        float vy;int n,q,d,boxes,refined,age;
        assert(in>>vy>>n>>q>>d>>boxes>>refined>>age);
        Key key={int(vy*8),n,q,d};
        if(age!=6||!rows.count(key))continue;
        for(auto &[b,pr]:p.at(int(vy*8))){
            V v=rows.at(key);trim(v);
            for(int r=0;r<5&&!v.empty();r++)v=previous(v,n,r,b,pr,false);
            if(v.empty())continue;
            printf("vy %.3f n%d q%d depth%d bounceIndex%d age%d",vy,n,q,d,b,pr.age);
            auto u=previous(v,n,5,b,pr,false,goal,true);
            assert(u.empty());
        }
    }
}
void regression(){
    // Archived JP input bank. Coordinates used solely as positive containment
    // controls of the actual reverse probes, never supplied to game software.
    // arch-slide-held 2127 -> 2133, with expiry and freefall on 2134.
    Test arch{{-3912.199462890625f,-3337.66259765625f,-7069.3486328125f},
              233.12924194335938f,-24602,-24602};
    float floor;
    assert(floorAt(arch.goal.x.l,arch.goal.y.l,arch.goal.z.l,floor)==1653);
    assert(arch.goal.y.l-floor>500);
    auto terminal=profiles(false).at(-600).at(limit);
    assert(terminal.age==30);
    // timer-chain-held 2083 -> 2084, timer 14 -> 15, wall 779 and bounce on 1585.
    Test chain{{-6819.f,-4149.11083984375f,-560.01708984375f},
               202.34103393554688f,-2855,-2855};
    Profile before;before.age=15;before.vy[0]=-56.f;
    assert(floorAt(-6819,chain.goal.y.l,chain.goal.z.l,floor)==1585);
    assert(floor==chain.goal.y.l&&-(-56.f-4.f)*.5f==30.f);
    for(bool wide:{false,true}){
        V test={arch.goal};
        for(int r=0;r<6;r++)test=previous(test,0,r,limit,terminal,wide,arch);
        assert(contains(test,{-2911.881103515625f,-2887.66259765625f,-6062.8720703125f}));
        auto bounced=previous({chain.goal},0,0,0,before,wide,chain);
        assert(contains(bounced,{-6819.f,-4101.7998046875f,-754.778076171875f}));
    }
    puts("JP trace containment passed for arch-slide-held 2127..2133 and timer-chain-held 2083..2084.");
}
struct Answer{
    int last=-1;
    Step open=none;
    bool refined=false;
};
Answer check(Key key,const V& boxes,const Profiles& p){
    auto [vy,n,q,d]=key;
    V start=boxes;trim(start);
    Answer a;a.refined=true;
    if(start.empty())return a;
    for(auto &[b,pr]:p.at(vy)){
        V v=start;
        for(int r=0;r<limit&&!v.empty();r++){
            a.last=max(a.last,r);
            v=previous(v,n,r,b,pr,false);
        }
        if(!v.empty()){
            unite(a.open,hull(v));a.last=limit;
        }
    }
    return a;
}
void go(const string& file,ofstream& table){
    auto p=profiles(true);
    auto rows=read(file);
    vector<Key> keys;
    for(auto &[k,v]:rows)keys.push_back(k);
    vector<Answer> results(keys.size());
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(int i=0;i<int(keys.size());i++)results[i]=check(keys[i],rows.at(keys[i]),p);
    int counts[limit+2]={},fine=0;
    for(int i=0;i<int(keys.size());i++){
        auto [vy,n,q,d]=keys[i];
        auto s=results[i];counts[s.last+1]++;
        fine+=s.refined;
        if(table.is_open())table<<vy*.125<<','<<n<<','<<q<<','<<d<<','<<rows.at(keys[i]).size()<<','
            <<s.refined<<','<<s.last+1<<'\n';
        if(valid(s.open)){
            printf("open %.3f %d %d %d",vy*.125,n,q,d);s.open.show();puts("");
        }
    }
    printf("classes %zu, refined %d\n",keys.size(),fine);
    for(int i=-1;i<limit;i++)printf("empty after %d prior movements %d\n",i+1,counts[i+1]);
    printf("open %d\n",counts[limit+1]);
    fflush(stdout);
}
}
int main(int argc,char**argv){
    using namespace precursor;
    setup();alt::indexBlocks();launch1585::build();
    certify();
    precursor::regression();
    if(argc==5&&string(argv[1])=="--last-six"){
        explain(argv[2],argv[4]);explain(argv[3],argv[4]);return 0;
    }
    ofstream table;
    if(argc==4){
        table.open(argv[3]);assert(table);
        table<<"vy,n,q,depth,boxes,refined,empty_after\n";
    }
    if(argc>1)go(argv[1],table);
    if(argc>2)go(argv[2],table);
    if(table.is_open()){table.close();assert(table);}
}
