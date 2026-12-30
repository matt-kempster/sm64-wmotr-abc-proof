// Remove the earlier support entirely. The only mandatory lower-floor
// test for an active slide is the final grounded quarter's drop.
// Reintroduce live slope, downhill facing and gap separately.
#define PSS_LEAD19_LIBRARY
#include "lead19.cpp"
namespace gap {
using namespace cover;
using Key=tuple<int,int,int>;
enum Kind {Free,Live,Down,Above,Off,AnyAbove,Count};
struct Stats{
    int calls=0;
    int qs[Count]{};
    I yaw[Count]={nil,nil,nil,nil,nil,nil};
    Step src[Count]={none,none,none,none,none,none};
    float best[Count]={-1e6,-1e6,-1e6,-1e6,-1e6,-1e6};
    set<int> ids[Count];
    void keep(int k,Step p,int a,int b,int q,int id=0,float diff=-1e6){
        add(src[k],p);qs[k]|=1<<(q-1);
        yaw[k]=hull(yaw[k],I(a,b));
        ids[k].insert(id);best[k]=max(best[k],diff);
    }
};
struct Patch {int id;I height;};
vector<Patch> surfaces[1024][1024];
void index(){
    // Upper-road queries only. Reject any request outside the index.
    for(int u=1024;u<8192;u++)for(int v=4096;v<8192;v++){
        for(auto t:grid[box(u,v)].f)if(t->y<.9998477f&&live(t->id)&&t->contains(u,v)){
            auto &cell=surfaces[u/side][v/side];
            float h=t->floor(u,v);
            auto it=find_if(cell.begin(),cell.end(),[&](auto &p){return t->id==p.id;});
            if(it==cell.end())cell.push_back({t->id,h});else it->height=hull(it->height,h);
        }
    }
}
bool downhill(int id,int a,int b,int j){
    int h=ts[id].ang;
    for(int k=-1;k<=1;k++){
        int l=h+k*65536;
        if(a-513*j-512<=l+16383&&b+513*j+512>=l-16383)return true;
    }
    return false;
}
// Bound the lowest earlier slope for each square of launch queries.
// Grant every first-quarter displacement with components in [-100,100].
// No requirement that the candidate poll itself can be reached.
float lowest(int i,int k){
    static thread_local unordered_map<int,float> memo;
    int key=i*1024+k;
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    Step p{{float(i*side),float(i*side+side)},{-800,-200},{float(k*side),float(k*side+side)}};
    pre(p,60,50);pre(p,30,24);
    p.x=p.x+I(-100,100);p.z=p.z+I(-100,100);
    assert(p.x.l>=1024&&p.z.l>=4096);
    float low=1e6;
    for(int u=int(p.x.l)/side;u<=min(int(p.x.h),8191)/side;u++)
    for(int v=int(p.z.l)/side;v<=min(int(p.z.h),8191)/side;v++)
        for(auto a:surfaces[u][v])low=min(low,a.height.l);
    return memo.emplace(key,low).first->second;
}
// After the body polls, the slope is queried here, before the first
// ground quarter. Even if the later heading is free, the first step
// still needs a slide-eligible floor to start a new automatic slide.
int slopes(Step p,int j,int a,int b,I speed,int q,Stats &r,bool detail){
    Step w=p;pre(w,60,50);pre(w,30,24);
    float radius=min(100.f,(speed.h+2.86f*j)*.25f+.05f);
    Step query{w.x+I(-radius,radius),p.y,w.z+I(-radius,radius)};
    assert(query.x.l>=1024&&query.z.l>=4096);
    int out=1<<Free;
    for(int i=int(query.x.l)/side;i<=min(int(query.x.h),8191)/side;i++)
    for(int k=int(query.z.l)/side;k<=min(int(query.z.h),8191)/side;k++){
        I dx=w.x-I(i*side,i*side+side),dz=w.z-I(k*side,k*side+side);
        float x=max({0.f,dx.l,-dx.h}),z=max({0.f,dz.l,-dz.h});
        if(x*x+z*z>radius*radius)continue;
        for(auto [id,y]:surfaces[i][k]){
            if(int(p.y.h)<y.l-78.f)continue;
            float diff=p.y.h-y.l;
            if(detail&&diff<0)continue;
            r.keep(Live,p,a,b,q,id,diff);out|=1<<Live;
            if(detail)r.keep(AnyAbove,p,a,b,q,id,diff);
            if(!downhill(id,a,b,j))continue;
            r.keep(Down,p,a,b,q,id,diff);out|=1<<Down;
            if(!detail)continue;
            r.keep(Above,p,a,b,q,id,diff);out|=1<<Above;
            if(p.y.h<=y.l+100.f)continue;
            r.keep(Off,p,a,b,q,id,diff);out|=1<<Off;
        }
    }
    return out;
}
int trial(const Group &g,Step box,int a,int b,I speed,int q,Stats &r){
    Vectors vs(a,b,g.n,g.j,speed);
    ++r.calls;
    if(check(box,vs,g.j,q,g.id==1597,true)!=4)return 0;
    r.keep(Free,box,a,b,q);
    int out=slopes(box,g.j,a,b,speed,q,r,false);
    assert(box.y.l>=-800&&box.y.h<=-200);
    for(int i=int(box.x.l)/side;i<=min(int(box.x.h),8191)/side;i++)
    for(int k=int(box.z.l)/side;k<=min(int(box.z.h),8191)/side;k++){
        I h=heights[i][k].y;
        I y=box.y;
        if(y.h<=h.l+100.f)y.h=min(y.h,h.h-78.f);
        if(int(y.l)>=h.h-78.f)y.l=max(y.l,nextafterf(h.l+100.f,INFINITY));
        if(y.l>y.h||lowest(i,k)>y.h)continue;
        Step u{lift::clip(box.x,{float(i*side),float(i*side+side)}),y,
               lift::clip(box.z,{float(k*side),float(k*side+side)})};
        float pad=0;
        if(!lift::floorCheck(u,lift::Launch,0,pad))continue;
        out|=slopes(u,g.j,a,b,speed,q,r,true);
    }
    return out;
}
int maxDistance(Step p){
    int d=-1000000;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
        if(distance(x+1,z+1)<=d)continue;
        float start=max(p.y.l,lowest(x/side,z/side));
        if(start>p.y.h)continue;
        float h;
        int f=floorAt(x,start,z,h);assert(f);
        for(auto t:grid[box(x,z)].f)if(t->contains(x,z)){
            if(t->id!=f||p.y.h>h+100.f)d=distance(x+1,z+1);
            break;
        }
    }
    return d;
}
void solve(Group &g,int span,int batch,int slices){
    Stats r;
    partition(g,span);
    if(!g.bins.empty()){
        for(int a=g.bins.front().first;a<=g.bins.back().second;a+=batch){
            int b=min(g.bins.back().second,a+batch-1);
            if(none_of(g.bins.begin(),g.bins.end(),[&](auto r){return a<=r.second&&b>=r.first;}))continue;
            for(auto t:g.tiles)for(int q=1;q<=4;q++){
                I y=t.y+I(-79.05f,.02f);
                for(int s=0;s<slices;s++){
                    Step p=t;
                    p.y={s?y.l+y.w()*s/slices:y.l,s+1==slices?y.h:y.l+y.w()*(s+1)/slices};
                    if(g.id==1612&&g.j==3){
                        Stats coarse;
                        trial(g,p,a,b,{287,385},q,coarse);
                        if(coarse.qs[AnyAbove]){
                            for(int u=a;u<=b;u+=512)
                            for(int v=287;v<385;v+=14)
                                trial(g,p,u,min(b,u+511),{float(v),float(v+14)},q,r);
                            continue;
                        }
                    }
                    trial(g,p,a,b,{287,385},q,r);
                }
            }
        }
    }
    #pragma omp critical
    {
        printf("group %d %d %d %d %zu %d",g.id,g.j,g.n,g.count,g.bins.size(),r.calls);
        for(int v:r.qs)printf(" %d",v);
        printf("\n");
        if(g.id==1597&&r.qs[AnyAbove])printf("edge %d\n",maxDistance(r.src[AnyAbove]));
        for(int i=0;i<Count;i++)if(r.qs[i]){
            printf("box %d %d %d %d %.0f %.0f %.3f",g.id,g.j,g.n,i,r.yaw[i].l,r.yaw[i].h,r.best[i]);r.src[i].show();
            for(int id:r.ids[i])printf(" %d",id);
            puts("");
        }
        fflush(stdout);
    }
}
}
int main(int argc,char **argv){
    assert(argc>=6);setup();cover::prepare();gap::index();
    map<gap::Key,cover::Group> groups;
    ifstream in(argv[1]),bin(argv[2]);assert(in&&bin);string line;
    while(getline(in,line)){
        cover::Group g;
        if(sscanf(line.c_str(),"cell %d %d %d %d %d %d %d %f %f %d",
           &g.j,&g.n,&g.id,&g.x,&g.X,&g.z,&g.Z,&g.lo,&g.hi,&g.count)==10)groups[{g.id,g.j,g.n}]=g;
    }
    set<gap::Key> wanted;
    while(getline(bin,line)){
        int f,j,n,a,b;
        if(sscanf(line.c_str(),"bin %d %d %d %d %d",&f,&j,&a,&b,&n)==5)
            groups.at({f,j,n}).bins.push_back({a,b});
        if(sscanf(line.c_str(),"group %d %d %d",&f,&j,&n)==3)wanted.insert({f,j,n});
    }
    assert(wanted.size()==19);
    vector<cover::Group> all;int total=0;
    for(auto k:wanted){auto &g=groups.at(k);total+=g.count;all.push_back(g);}
    assert(total==465250);
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(all.size());i++)if(argc==6||all[i].id==atoi(argv[6]))
        gap::solve(all[i],atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
}
