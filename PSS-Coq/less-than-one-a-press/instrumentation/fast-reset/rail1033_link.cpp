// Test one legal immediate re-launch between two airborne butt slides.
// Read only static PSS tables and the archived projection envelopes.
#define RAIL1033_CHAIN_LIBRARY
#include "rail1033_chain.cpp"

namespace link1033 {
using namespace launch1585;
using namespace chain1033;
using ground1033::milli;
using edge1033::scale;
using edge1033::slack;
#ifndef RAIL_SUPPORT_TILE
#define RAIL_SUPPORT_TILE 16
#endif
constexpr int side=RAIL_SUPPORT_TILE, stride=16384/side;
static_assert(side>0&&16384%side==0);
struct Face {
    int id;
    Step place;
    I band;
    Step drop=late::none;
};
struct Block {
    bool ready=false;
    vector<Face> possible;
};
vector<Block> cache(stride*stride);
long long columns=0;
void initBlock(int i){
    auto &a=cache[i];a.ready=true;
    int x0=(i/stride)*side-8192,z0=(i%stride)*side-8192;
    for(int x=x0;x<x0+side;x++)for(int z=z0;z<z0+side;z++){
        if(!inrange(x,z))continue;
        ++columns;
        int prev=8192;
        for(auto u:grid[box(x,z)].f)if(u->contains(x,z)){
            float h=u->floor(x,z);
            int low=max(-8191,int(ceil(h-78.f)));
            if(low>=prev)continue;
            I y(span(low).l,span(prev-1).h);
            int id=u->id;Step s{span(x),h,span(z)};
            auto it=find_if(a.possible.begin(),a.possible.end(),[=](const Face& b){return b.id==id;});
            if(it==a.possible.end()){
                a.possible.push_back({id,s,y});it=a.possible.end()-1;
            }else {unite(it->place,s);it->band=hull(it->band,y);}
            // The selected floor must still be returned at a height
            // permitting the drop in this very column. Retain its hull.
            if(y.h>h+100.f)unite(it->drop,{s.x,{max(y.l,h+100.f),y.h},s.z});
            // Independently check the integer endpoints in the table.
            for(int k:{low,prev-1}){
                float level;int id2=floorAt(float(x),float(k),float(z),level);
                assert(id2==id&&level==h);
            }
            prev=low;
        }
    }
}
// For every containing triangle in list order, its integer eligibility
// starts at ceil(h - 78). Stop its band where an earlier one wins.
template<class F> void selectFloor(Step p,F emit){
    crop(p);if(!valid(p))return;
    for(int a=(int(p.x.l)+8192)/side;a<=(int(p.x.h)+8192)/side;a++)
    for(int b=(int(p.z.l)+8192)/side;b<=(int(p.z.h)+8192)/side;b++){
        int i=a*stride+b;
        if(!cache[i].ready)initBlock(i);
        for(auto &u:cache[i].possible){
            if(!p.y.meets(u.band)||!p.x.meets(u.place.x)||!p.z.meets(u.place.z))continue;
            Step r={clip(p.x,u.place.x),clip(p.y,u.band),clip(p.z,u.place.z)};
            emit(r,u.place.y,u.id,i,u.drop);
        }
    }
}
long long wide=0;
inline thread_local long long optionalLists=0;
// On request, retain the dependence of each push on the input
// coordinates. All walls in the same query see the same original point.
// The first and last ids are sufficient only with at most two contacts.
bool affineContacts=false;
void intersectAffine(twin::Side &s,I x,I y,I z,int r){
    if(s.count<1||s.count>2)return;
    // Keep the old interval unchanged outside the rounding budget.
    auto small=[](I v){return v.l>=-9000&&v.h<=9000;};
    if(!small(x)||!small(y)||!small(z))return;
    double a=1,b=0,c=0,d=0,e=0,f=1,g=0,h=0;
    for(int j=0;j<s.count;j++){
        auto &t=ts[j?s.w:s.u];
        double u=t.x,v=t.y,w=t.z,p=t.o;
        if(fabs(u)>1.001||fabs(v)>1.001||fabs(w)>1.001||fabs(p)>30000)return;
        a-=u*u;b-=u*v;c-=u*w;d+=u*(r-p);
        e-=w*u;g-=w*v;f-=w*w;h+=w*(r-p);
    }
    // Every term is evaluated in binary64 here. Pad the game projection
    // by .125 per contact for binary32 products, sums and stored positions.
    auto extremum=[](double k,I t){return k>=0?k*t.l:k*t.h;};
    auto range=[&](double k,double l,double m,double p){
        double lo=p+extremum(k,x)+extremum(l,y)+extremum(m,z);
        double hi=p-extremum(-k,x)-extremum(-l,y)-extremum(-m,z);
        return I(float(lo-.125*s.count),float(hi+.125*s.count));
    };
    s.x=clip(s.x,range(a,b,c,d));
    s.z=clip(s.z,range(e,g,f,h));
}
template<class F> void wallPass(Step p,int up,int radius,F emit){
    crop(p);if(!valid(p))return;
    twin::Side hit[128];bool unchanged=false;
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
        int u=i*128-8192,v=j*128-8192;
        I x=clip(p.x,{float(u-1),float(u+128)});
        I z=clip(p.z,{float(v-1),float(v+128)});
        bool free=true;
        int n=twin::hits({x,p.y+up,z},radius,grid[i+dim*j].w,
                         {{-30000,30000},0,{-30000,30000}},hit,free);
        if(n<0){
            if(affineContacts){
                // More than 128 possible ordered contact lists. Give each
                // wall its full optional displacement from the same input.
                ++optionalLists;
                I ax=x,az=z,y=p.y+up;
                for(auto t:grid[i+dim*j].w){
                    if(y.l>t->high||y.h<t->low)continue;
                    I d=x*t->x+y*t->y+z*t->z+t->o;
                    if(d.l>radius||d.h< -radius)continue;
                    I force(0,radius-max(-float(radius),d.l));
                    ax=ax+force*t->x;
                    az=az+force*t->z;
                }
                emit(Step{ax,p.y,az});
                continue;
            }
            ++wide;Step b=p;walls(b,up,radius,false);emit(b);return;
        }
        unchanged|=free;
        for(int k=0;k<n;k++){
            if(affineContacts)intersectAffine(hit[k],x,p.y+up,z,radius);
            Step q{hit[k].x,p.y,hit[k].z};
            if(valid(q))emit(q);
        }
    }
    if(unchanged)emit(p);
}
template<class F> void pollBody(Step p,F emit){
    wallPass(p,60,50,[&](Step q){wallPass(q,30,24,emit);});
}
Step groundWalls(Step p){
    // Do not merge between distinct landing tiles or slope choices.
    for(auto [up,r]:{pair{30,24},pair{60,50}}){
        Step b=late::none;
        wallPass(p,up,r,[&](Step q){unite(b,q);});
        if(!valid(b))return b;
        p=b;
    }
    return p;
}

// The legacy land[t] still grants all its first-flight arrivals. Intersect
// each triangle separately with each support tile before the body polls.
using Root=tuple<int,int,int,int>;
struct Start{Step p=late::none;unsigned mask=0;int id=0,slope=0,tile=0;};
map<Root,Start> starts;
long long changes=0;
void collect(){
    startYaw=-9716;endYaw=-9581;
    origin={{1330,1623},{-2239,-2221},{-5034,-4886}};
    edge1033::prepare();buildIndex();ax.init(false);az.init(true);turns();
    for(auto &tile:tiles){
        chain1033::live.push_back(tile);
        if(ts[tile.id].y>=.9848077f)chain1033::flat.push_back(tile);
    }
    forward({origin});
    long long all=0;
    for(int t=2;t<=30;t++){
        map<tuple<int,int,int,int>,Step> bodyBoxes;
        for(auto &[fid,p]:chain1033::land[t].floors){
            if(p.y.h< -3000)continue;
            // The air query precedes the snap to p.y. Only the
            // subsequent body queries use the snapped height.
            selectFloor({p.x,p.y+I(-81,1),p.z},[&](Step s,I h,int id,int i,Step){
                if(id!=fid)return;
                s.y=clip(p.y,h);if(!valid(s))return;
                pollBody(s,[&](Step q){
                    selectFloor(q,[&](Step b,I,int u,int k,Step){
                        // Body floor selection leaves the old height intact.
                        // Keep the original and selected triangle identities.
                        auto key=make_tuple(id,i,u,k);
                        unite(bodyBoxes.try_emplace(key,late::none).first->second,b);
                    });
                });
            });
        }
        for(auto &[k,s]:bodyBoxes){
            auto [id,i,u,j]=k;
            auto &a=starts[k];unite(a.p,s);a.mask|=1u<<t;a.id=id;a.slope=u;a.tile=i;
            changes+=id!=u;
        }
        all+=bodyBoxes.size();
        printf("L %d parent boxes %zu\n",t,bodyBoxes.size());
    }
    printf("Parent count %lld including %lld different body floors, %lld columns, %lld wide probes\n",all,changes,columns,wide);
    printf("Distinct starting supports %zu\n",starts.size());fflush(stdout);
}
struct Angle{
    int a,b,top;
    I x=0,z=0;
};
int spend(int n,int turn){
    if(turn>513*n)return -1000000;
    return ground1033::boost(n,turn)-1347*n;
}
int gap(int a,int b,int c,int d){return max({a-d,c-b,0});}
constexpr int width=1024,BINS=33;
Angle angles[BINS];
int topBefore[31][BINS];
void input(){
    for(int i=0;i<BINS;i++){
        int a=-26624+width*i,b=a+width-1;
        I x=late::empty,z=late::empty;
        for(int f=a;f<=b;f+=16){x=hull(x,sn(f));z=hull(z,cs(f));}
        angles[i]={a,b,303000,x,z};
        for(int t=2;t<=30;t++){
            int k=max(0,gap(startYaw,endYaw,a,b)-512);
            topBefore[t][i]=297616+spend(t,k);
        }
    }
    assert(angles[0].a<=startYaw-512-513*30&&angles[BINS-1].b>=endYaw+512+513*30);
}
struct Law{I x=0,z=0;int cap=0;};
Law slide(int floor,Angle b){
    auto &u=ts[floor];
    float g=10.f*sqrtf(u.x*u.x+u.z*u.z),sx=sn(u.ang),sz=cs(u.ang);
    // Slope may oppose the direction. Enclose the largest possible
    // projection and keep the full force if the cone is too wide.
    double dot=(b.x*sx+b.z*sz).h;
    double force=min(double(g),max(0.,double(g)*(dot+.111))+double(g)*g/450);
    int cap=b.top+250+int(ceil(force*1000));
    // From release to 1033 there are at most 30 air movements.
    if(cap+4800<300500)return {};
    float top=b.top*.001f+.005f;
    I x=slack(scale(b.x,285,top),.004f),z=slack(scale(b.z,285,top),.004f);
    x=x+scale(z,-.05001f,.05001f);
    z=z-scale(x,-.05001f,.05001f);
    auto term=[&](I v,float d){
        return scale(slack(scale(v,.99f,1.01f)+scale(I(g*d),.49f,1.f),.01f),.85f,1.f)*.25f;
    };
    return {term(x,sx),term(z,sz),cap};
}

struct Link{int root,turn,q,gain;Step exit;};
vector<Start> origins;
vector<Link> links;
int bestGain[31][BINS]={};
long long trials=0;
void generate(){
    input();
    for(auto &[key,par]:starts)origins.push_back(par);
    starts.clear();
    for(int j=0;j<int(origins.size());j++){
        auto &a=origins[j];
        for(int i=0;i<BINS;i++){
            auto v=slide(a.slope,angles[i]);
            int gain=v.cap-303000;
            bool viable=false;
            for(int t=2;t<=30;t++)if(a.mask&(1u<<t)){
                assert(gain<=grade[t]);
                bestGain[t][i]=max(bestGain[t][i],gain);
                if(topBefore[t][i]+grade[t]+4800>=300500)viable=true;
            }
            if(!viable)continue;
            ++trials;
            Step p=a.p;I norm=ts[a.slope].y;
            for(int q=1;q<=4&&valid(p);q++){
                p.x=p.x+slack(scale(v.x,norm.l,norm.h),.002f);
                p.z=p.z+slack(scale(v.z,norm.l,norm.h),.002f);
                Step next=late::none,dropAt=late::none;
                I normals=late::empty;
                Step u=groundWalls(p);
                if(!valid(u))break;
                selectFloor(u,[&](Step s,I h,int id,int,Step drop){
                    if(s.y.h>h.l+100.f){
                        auto d=launch1585::cut(s,drop);
                        if(valid(d))unite(dropAt,d);
                    }
                    if(q==4||s.y.l>h.h+100.f)return;
                    s.y=clip(h,s.y+I(-100.01f,79.01f));
                    if(!valid(s))return;
                    unite(next,s);normals=hull(normals,ts[id].y);
                });
                if(valid(dropAt)){
                    links.push_back({j,i,q,gain,dropAt});
                }
                p=next;norm=normals;
            }
        }
    }
    printf("Local tests %lld, launch envelopes %zu, %lld columns, %lld wide\n",trials,links.size(),columns,wide);fflush(stdout);
}

// Index each ordered wall response by the full corrected X/Z box.
// A push from the far side of the course cannot help merely because
// it matches one coordinate. Keep the identity as an extra option.
struct WallTree {
    struct Group {
        Step raw=late::none,out=late::none;
        int l,r,first=-1,other=-1;
    };
    vector<Group> nodes;
    vector<Patch> *patch;
    int build(int l,int r){
        Group n;n.l=l;n.r=r;
        for(int i=l;i<r;i++){
            auto &s=(*patch)[i];
            unite(n.raw,{s.x,0,s.z});unite(n.out,{s.afterX,0,s.afterZ});
        }
        int j=nodes.size();nodes.push_back(n);
        if(r-l>8){
            int m=(l+r)/2;
            bool x=n.out.x.w()>n.out.z.w();
            auto pos=[&](const Patch&s){auto a=x?s.afterX:s.afterZ;return a.l+a.h;};
            auto v=patch->begin();
            nth_element(v+l,v+m,v+r,[&](const Patch &a,const Patch &b){return pos(a)<pos(b);});
            nodes[j].first=build(l,m);nodes[j].other=build(m,r);
        }
        return j;
    }
    void query(const Step &a,Step &b,int j=0)const{
        auto &n=nodes[j];
        if(!a.x.meets(n.out.x)||!a.z.meets(n.out.z))return;
        if(n.raw.x.l>=b.x.l&&n.raw.x.h<=b.x.h&&n.raw.z.l>=b.z.l&&n.raw.z.h<=b.z.h)return;
        if(n.first>=0){query(a,b,n.first);query(a,b,n.other);return;}
        for(int i=n.l;i<n.r;i++){
            auto &v=(*patch)[i];
            if(!a.x.meets(v.afterX)||!a.z.meets(v.afterZ))continue;
            auto x=clip(v.x,a.x-v.dx),z=clip(v.z,a.z-v.dz);
            if(x.l<=x.h&&z.l<=z.h){b.x=hull(b.x,x);b.z=hull(b.z,z);}
        }
    }
} rewindWall[2][nb];
void prepareInverse(){
    for(int k=0;k<2;k++)for(int j=0;j<nb;j++){
        auto &a=rewindWall[k][j];a.patch=&indexWall[k][j];a.build(0,a.patch->size());
    }
}
void rewindPass(Step &s,int up,int k){
    int i=int(floor((s.y.l+up-ymin)/32)),j=int(floor((s.y.h+up-ymin)/32));
    if(i<0||j>=nb){s.x=s.z={-8192,8192};return;}
    Step a=s;
    for(;i<=j;i++)rewindWall[k][i].query(a,s);
    crop(s);
}
struct Row{
    string target;
    int t,f,n,id,lo,hi,v0,v1;
    Step p=late::none;
    bool measured()const{return target=="Measured band";}
};
vector<Row> rows[31];
void readTable(const char *path){
    ifstream file(path);string line;
    if(!getline(file,line)||line!="target,t,f,n,floor,xmin,xmax,ymin,ymax,zmin,zmax,yaw_min,yaw_max,speed_min,speed_max")throw runtime_error("chain table header");
    while(getline(file,line)){
        Row a;auto i=line.find(',');a.target=line.substr(0,i);
        if(!a.measured()&&a.target!="Full rail")throw runtime_error("unexpected target");
        string tail=line.substr(i+1);replace(tail.begin(),tail.end(),',',' ');
        istringstream in(tail);double v0,v1;
        auto &p=a.p;
        if(!(in>>a.t>>a.f>>a.n>>a.id>>p.x.l>>p.x.h>>p.y.l>>p.y.h>>p.z.l>>p.z.h>>a.lo>>a.hi>>v0>>v1)
            ||a.t<2||a.t>30||a.f<1||a.n<1||a.n+a.f>30||!valid(p)||a.lo>a.hi||v0>v1)
            throw runtime_error("invalid chain row");
        a.v0=int(floor(v0*1000));a.v1=int(ceil(v1*1000));rows[a.t].push_back(a);
    }
}
map<pair<int,int>,Move> moves;
Move motion(int lo,int hi){
    auto [it,fresh]=moves.try_emplace({lo,hi});
    if(fresh){
        auto d=twin::step(0,{295.f,318.f},lo,hi);
        it->second={d.x,d.z};
    }
    return it->second;
}
// Reverse the new flight to its first air update. At B2 all four
// contact quarters are possible. Earlier air updates must run in full.
Step rewindFlight(const Row &a){
    auto p=a.p;p.y=p.y+I(-81,1);
    for(int r=0;r<a.f;r++){
        auto d=motion(a.lo-513*r,a.hi+513*r);
        float dy=min(18.75f,float(a.f-1-r));
        auto all=late::none;
        for(int q=1;q<=4;q++){
            rewindPass(p,30,1);rewindPass(p,150,1);
            p.x=p.x-d.x;p.z=p.z-d.z;p.y=p.y+dy+I(-.002f,.002f);
            crop(p);if(!valid(p))break;
            if(!r||q==4)unite(all,p);
        }
        if(!valid(all))return late::none;
        p=all;rewindPass(p,30,0);rewindPass(p,60,1);
    }
    return p;
}

struct Node{
    Step box=late::none;
    int from,to,left=-1,right=-1;
    unsigned mask=0;
    int gain=0;
};
struct Tree {
    vector<int> list;
    vector<Node> nodes;
    int build(int l,int r){
        int id=nodes.size();
        Node n;n.from=l;n.to=r;
        for(int j=l;j<r;j++){
            auto &a=links[list[j]];
            unite(n.box,a.exit);n.mask|=origins[a.root].mask;
            n.gain=max(n.gain,a.gain);
        }
        nodes.push_back(n);
        if(r-l>10){
            auto s=n.box;
            int axis=s.x.w()>s.z.w()?0:2;
            if(s.y.w()>max(s.x.w(),s.z.w()))axis=1;
            auto coord=[&](int j){
                auto p=links[j].exit;I a=axis==0?p.x:axis==1?p.y:p.z;
                return a.l+a.h;
            };
            int m=(l+r)/2;
            nth_element(list.begin()+l,list.begin()+m,list.begin()+r,[&](int a,int b){
                float x=coord(a),y=coord(b);return x==y?a<b:x<y;
            });
            int u=build(l,m),v=build(m,r);
            if(nodes[u].gain<nodes[v].gain)swap(u,v);
            nodes[id].left=u;nodes[id].right=v;
        }
        return id;
    }
    int find(Step p,int t,int gain,int id=0)const{
        const auto &n=nodes[id];
        if(!(n.mask&(1u<<t))||n.gain<gain||!valid(launch1585::cut(p,n.box)))return -1;
        if(n.left>=0){
            int l=find(p,t,gain,n.left);
            return l>=0?l:find(p,t,gain,n.right);
        }
        for(int j=n.from;j<n.to;j++){
            int k=list[j];auto &a=links[k];
            if(a.gain>=gain&&(origins[a.root].mask&(1u<<t))&&valid(launch1585::cut(a.exit,p)))return k;
        }
        return -1;
    }
} tree[BINS];

// Given a heading interval before the slide, how much gain must come
// from that slide? Every split tests both the local and combined turn.
int required(const Row &a,int i,int target){
    int l=a.measured()?-13872:-14322,h=a.measured()?-13857:-13298;
    int x=angles[i].a-512,z=angles[i].b+512;
    int t=a.t,f=a.f,n=a.n;
    int first=topBefore[t][i];
    int toB=spend(f,gap(x,z,a.lo,a.hi)),last=spend(n,gap(a.lo,a.hi,l,h));
    int air=min(toB+last,spend(f+n,gap(x,z,l,h)));
    int b=min(first+toB,297616+spend(t+f,max(0,gap(startYaw,endYaw,a.lo,a.hi)-1024)));
    int end=min({b+last,first+air,297616+spend(t+f+n,max(0,gap(startYaw,endYaw,l,h)-1024))});
    if(a.v1+last<target)return 1000000;
    return max(a.v0-b,target-end);
}
struct Result{
    bool loose=false,separate=false,strict=false;
    int k=-1,need=0;
    Step where=late::none;
};
Result test(const Row &a){
    Result b;
    Step p=rewindFlight(a);if(!valid(p))return b;
    for(int i=0;i<BINS;i++){
        auto &index=tree[i];if(index.list.empty())continue;
        int g=required(a,i,a.measured()?301079:300500);
        if(g>grade[a.t]||index.find(p,a.t,0)<0)continue;
        b.loose=true;
        if(g>bestGain[a.t][i])continue;
        b.separate=true;
        int k=index.find(p,a.t,g);if(k<0)continue;
        int d=required(a,i,a.measured()?301079:300586);
        int j=d==g?k:index.find(p,a.t,d);
        b.k=j<0?k:j;b.need=g;b.strict=j>=0;
        b.where=launch1585::cut(p,links[b.k].exit);
        if(b.strict)break;
    }
    return b;
}

// Independent scan of every local envelope for the former shortest
// measured row. No tree pruning. Exposes the speed/edge conflict.
void explain(const Row &a,const Result &testResult){
    auto p=rewindFlight(a);assert(valid(p));
    printf("Measured t10 f1 n4 1502 needs a release in");p.show();puts("");
    int best=INT_MIN;
    for(int i=0;i<BINS;i++){
        int g=required(a,i,301079);
        if(g>grade[a.t])continue;
        int local=-1,face=-1;float east=-1e6f;set<int> slopes;
        for(auto &v:links){
            auto &r=origins[v.root];
            if(v.turn!=i||!(r.mask&(1u<<a.t)))continue;
            if(v.gain>=g){east=max(east,v.exit.x.h);slopes.insert(r.slope);}
            if(!valid(launch1585::cut(p,v.exit)))continue;
            if(v.gain>local){local=v.gain;face=r.slope;}
        }
        if(local>=0)best=max(best,local-g);
        printf("  yaw %d..%d need %d any %d local %d floor %d fast east %.5f slopes",
            angles[i].a,angles[i].b,g,bestGain[a.t][i],local,face,east);
        for(auto f:slopes)printf(" %d",f);
        puts("");
    }
    assert((best>=0)==(testResult.k>=0));
    printf("  best local allowance less required gain %d milli\n",best);
}

// Check the shortest remaining rows in the opposite direction too.
// Start with each eligible subset of each release, never a single
// point drawn from the CSV. Only the last update of a leg may be short.
Step airWalls(Step p,int up,int r,bool fine){
    Step b=late::none;
    auto merge=[&](Step s){unite(b,s);};
    wallPass(p,up,r,merge);
    if(!fine||!valid(b))return b;
    // Subdivide without dropping any point. Avoid growing a wall
    // displacement at one end of a box from positions at the other.
    int nx=min(24,max(1,int(ceil(p.x.w()/16)))),nz=min(24,max(1,int(ceil(p.z.w()/16))));
    auto edge=[](I v,int n,int i){return i==0?v.l:i==n?v.h:v.l+v.w()*(float(i)/n);};
    Step local=late::none;
    for(int i=0;i<nx;i++)for(int j=0;j<nz;j++)
        wallPass({{edge(p.x,nx,i),edge(p.x,nx,i+1)},p.y,{edge(p.z,nz,j),edge(p.z,nz,j+1)}},
            up,r,[&](Step s){unite(local,s);});
    return launch1585::cut(b,local);
}
Step leg(Step p,Step goal,int steps,int bounce,int lo,int hi,int endLo,int endHi,bool fine=false){
    Step result=late::none;
    for(int j=1;j<=steps;j++){
        int a=max(lo-513*j,endLo-513*(steps-j)),b=min(hi+513*j,endHi+513*(steps-j));
        if(a>b)return late::none;
        auto d=motion(a,b);
        float vy=max(-18.75f,min(9.375f,.5f*bounce)-(j-1));
        p=airWalls(p,60,50,fine);if(!valid(p))break;
        p=airWalls(p,30,24,fine);if(!valid(p))break;
        for(int q=1;q<=4;q++){
            p.x=p.x+d.x;p.z=p.z+d.z;p.y=p.y+vy+I(-.002f,.002f);
            p=airWalls(p,150,50,fine);if(!valid(p))return result;
            p=airWalls(p,30,50,fine);if(!valid(p))return result;
            crop(p);if(!valid(p))return result;
            if(j==steps){
                auto land=p;land.y=land.y+I(-1,81);
                auto hit=launch1585::cut(land,goal);if(valid(hit))unite(result,hit);
            }
        }
    }
    return result;
}
struct Check{
    int reach=0,k=-1;
    Step release=late::none;
};
void follow(const Row &a,FILE *out,Step rail,int limit=0){
    if(!limit)limit=a.measured()?19:15;
    if(a.t+a.f+a.n>limit)return;
    auto p=rewindFlight(a);
    Step target=a.measured()?Step{{691.1456298828125f,691.2503662109375f},-2347.314453125f,
        {-5777.91162109375f,-5777.8544921875f}}:rail;
    Check c;
    int tested=0;
    for(int i=0;i<BINS&&c.reach<2;i++){
        auto yaw=angles[i];
        int g=required(a,i,a.measured()?301079:300500);
        if(g>bestGain[a.t][i])continue;
        for(int k:tree[i].list){
            auto &v=links[k];
            if(v.gain<g||!(origins[v.root].mask&(1u<<a.t)))continue;
            Step start=launch1585::cut(p,v.exit);if(!valid(start))continue;
            ++tested;
            auto b=leg(start,a.p,a.f,0,yaw.a-512,yaw.b+512,a.lo,a.hi);
            if(!valid(b))continue;
            {
                auto x=leg(start,a.p,a.f,0,yaw.a-512,yaw.b+512,a.lo,a.hi,true);
                b=launch1585::cut(b,x);
                if(!valid(b))continue;
            }
            if(!c.reach)c={1,k,start};
            auto finish=leg(b,target,a.n,a.f,a.lo,a.hi,a.measured()?-13872:-14322,a.measured()?-13857:-13298);
            if(!valid(finish))continue;
            {
                auto y=leg(b,target,a.n,a.f,a.lo,a.hi,a.measured()?-13872:-14322,a.measured()?-13857:-13298,true);
                if(!valid(y))continue;
            }
            c={2,k,start};break;
        }
    }
    assert(tested>0);
    fprintf(out,"%s,%d,%d,%d,%d,%d,%d",a.target.c_str(),a.t,a.f,a.n,a.id,tested,c.reach);
    if(c.k<0){fputs(",,,,,,,,,,,,,,\n",out);return;}
    auto &v=links[c.k];auto &o=origins[v.root];auto h=angles[v.turn];auto d=c.release;
    fprintf(out,",%d,%d,%d,%d,%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",o.id,o.slope,
        (o.tile/stride)*side-8192,(o.tile%stride)*side-8192,h.a,h.b,v.q,v.gain,
        d.x.l,d.x.h,d.y.l,d.y.h,d.z.l,d.z.h);
}

void report(FILE *out,FILE *early){
    Step rail=late::none;
    for(auto &t:chain1033::live)if(t.id==1033)unite(rail,t.b);
    assert(valid(rail));
    fputs("target,t,f,n,floor,tested,reach,landing,slope,cell_x,cell_z,yaw_lo,yaw_hi,q,gain_milli,xmin,xmax,ymin,ymax,zmin,zmax\n",early);
    cache.clear();
    prepareInverse();
    for(int j=0;j<int(links.size());j++)tree[links[j].turn].list.push_back(j);
    for(auto &b:tree)if(!b.list.empty())b.build(0,b.list.size());
    fputs("target,t,f,n,floor,old_grade,any_slope,local,strict,landing,cell_x,cell_z,selected,yaw_lo,yaw_hi,q,gain_milli,need_milli,xmin,xmax,ymin,ymax,zmin,zmax\n",out);
    int total[2][5]={};
    for(int t=2;t<=30;t++){
        for(auto &a:rows[t]){
            auto b=test(a);
            if(a.measured()&&t==10&&a.f==1&&a.n==4&&a.id==1502)explain(a,b);
            fprintf(out,"%s,%d,%d,%d,%d,%d,%d,%d,%d",a.target.c_str(),t,a.f,a.n,a.id,
                int(b.loose),int(b.separate),int(b.k>=0),int(b.strict));
            auto &l=total[a.measured()];l[0]++;l[1]+=b.loose;l[2]+=b.separate;l[3]+=b.k>=0;l[4]+=b.strict;
            if(b.k>=0){
                follow(a,early,rail);
                auto &v=links[b.k];auto &o=origins[v.root];auto &c=angles[v.turn];auto p=b.where;
                assert(v.gain>=b.need&&b.separate&&b.loose&&valid(p));
                fprintf(out,",%d,%d,%d,%d,%d,%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",
                    o.id,(o.tile/stride)*side-8192,(o.tile%stride)*side-8192,o.slope,c.a,c.b,
                    v.q,v.gain,b.need,p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
            }else fputs(",,,,,,,,,,,,,,,\n",out);
        }
        printf("t=%d rows=%zu grade=%d\n",t,rows[t].size(),grade[t]);fflush(stdout);
    }
    for(int i:{1,0}){
        auto &a=total[i];
        printf("%s rows %d legacy gain %d any selected gain %d same slope %d stricter %d\n",
            i?"Measured":"Broad",a[0],a[1],a[2],a[3],a[4]);
    }
}
}
#ifndef RAIL1033_LINK_LIBRARY
int main(int argc,char **argv){
    if(argc!=4)return 2;
    link1033::readTable(argv[1]);
    auto out=fopen(argv[2],"wx");if(!out)return 3;
    auto early=fopen(argv[3],"wx");if(!early){fclose(out);return 3;}
    link1033::collect();link1033::generate();link1033::report(out,early);
    return (fclose(out)==0 && fclose(early)==0)?0:4;
}
#endif
