// Cover all retained bounce regions with outward enclosures, including
// fractional positions throughout each integer floor-query cell.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main lift41_main
#include "lift41.cpp"
#undef main
#pragma GCC diagnostic pop
namespace cover {
const I nil(1e6,-1e6);
const Step none{nil,nil,nil};
const I pad(-.002f,.002f);
bool alignGround=true;
constexpr float target=292.61474609375f;
struct Group{
    int j,n,id,x,X,z,Z,count;
    float lo,hi;
    vector<pair<int,int>> bins;
    vector<Step> tiles;
};
void add(Step &p,Step a){
    p.x=hull(p.x,a.x);p.y=hull(p.y,a.y);p.z=hull(p.z,a.z);
}
// A tile stores the extrema of the FIRST covering static floor ignoring
// Y. If even the lowest Y passes its height test, it must be selected.
// Otherwise grant the entire tile and refine later if needed.
constexpr int side=8;
struct Range {I y=nil,surface=nil;};
// Set once before prepare(). Earlier launch surveys can cover more
// elevations than the original 19 groups without changing their defaults.
I supportY(-800,-200);
int supportStride=1; // A power of two set before prepare(). Only widens prior().
Range heights[8192/side][8192/side];
void prepare(){
    for(int x=0;x<8192;x++)for(int z=0;z<8192;z++){
        float h=-1e6;
        Range &b=heights[x/side][z/side];
        for(auto f:grid[box(x,z)].f)if(f->contains(x,z)){
            float v=f->floor(x,z);
            if(h< -1e5)h=v;
            if(supportY.meets(v))b.surface=hull(b.surface,v);
        }
        b.y=hull(b.y,h);
    }
}
// Interval of prior support heights. The air start is after the last
// ground step. Undo both pushes, travel and the optional body pushes
// before the step. Use a larger vertical range for cached results.
I prior(int i,int k){
    static thread_local unordered_map<int,I> memo;
    i-=i%supportStride;k-=k%supportStride;
    int key=i*1024+k;
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    Step p{{float(i*side),float((i+supportStride)*side)},supportY,{float(k*side),float((k+supportStride)*side)}};
    pre(p,60,50);pre(p,30,24);
    p.x=p.x+I(-100,100);p.z=p.z+I(-100,100);
    pre(p,30,24);pre(p,60,50);
    if(p.x.l<=0||p.z.l<=0||p.x.h>8191||p.z.h>8191)
        return memo.emplace(key,supportY).first->second; // No exclusion outside the cached grid.
    I s=nil;
    for(int u=int(p.x.l)/side;u<=min(8191,int(p.x.h))/side;u++)
    for(int v=int(p.z.l)/side;v<=min(8191,int(p.z.h))/side;v++)
        s=hull(s,heights[u][v].surface);
    return memo.emplace(key,s+I(-1,1)).first->second;
}
bool clear(Step &p,int extra,bool requirePrior=true){
    assert(p.x.l>0&&p.z.l>0&&p.y.h<0);
    Step a=none;
    for(int i=int(p.x.l)/side;i<=min(int(p.x.h),8191)/side;i++)
    for(int k=int(p.z.l)/side;k<=min(int(p.z.h),8191)/side;k++){
        I y=heights[i][k].y,r=p.y;
        if(int(p.y.l)>=y.h-78.f)r.l=max(p.y.l,nextafterf(y.l+extra,INFINITY));
        if(p.y.h<=y.l+extra)r.h=min(r.h,y.h-78.f);
        if(r.l>r.h)continue;
        if(extra&&requirePrior){
            assert(p.y.l>=supportY.l+1&&p.y.h<=supportY.h-1);
            r=lift::clip(r,prior(i,k));
            if(int(r.l)>=y.h-78.f)r.l=max(r.l,nextafterf(y.l+extra,INFINITY));
        }
        if(r.l>r.h)continue;
        add(a,{lift::clip(p.x,{float(i*side),float(i*side+side)}),r,
               lift::clip(p.z,{float(k*side),float(k*side+side)})});
    }
    p=a;return p.y.l<=p.y.h;
}
// Preserve the correlation of the two coordinates through the final
// ground displacement. For every small launch tile find possible prior
// supports with matching Y. An optional frame poll can move the start.
bool nearSupport(Step launch,int a,int b,float radius,bool aligned){
    Step want=launch;
    pre(want,60,50);pre(want,30,24);
    Step p=want;
    p.x=p.x+I(-100,100);p.z=p.z+I(-100,100);
    pre(p,30,24);pre(p,60,50);
    assert(p.x.l>0&&p.z.l>0);
    float mid=(a+b)*.5f;
    for(int i=int(p.x.l)/side;i<=min(int(p.x.h),8191)/side;i++)
    for(int k=int(p.z.l)/side;k<=min(int(p.z.h),8191)/side;k++){
        I y=lift::clip(heights[i][k].surface+I(-1,1),p.y);
        if(y.l>y.h)continue;
        Step start{{float(i*side),float(i*side+side)},y,{float(k*side),float(k*side+side)}};
        pushBox(start,60,50);pushBox(start,30,24);
        I dx=want.x-start.x,dz=want.z-start.z;
        float x=max({0.f,dx.l,-dx.h}),z=max({0.f,dz.l,-dz.h});
        if(x*x+z*z>radius*radius)continue;
        // Positive slide speed requires facing within a quarter turn
        // of the slide yaw. Allow another 64 units for table rounding.
        if(aligned && (dx*sn(int(mid))+dz*cs(int(mid))).h<
           -radius*((b-a)*.5f+64.f)/10430.f-.02f)continue;
        return true;
    }
    return false;
}
bool compatible(Step p,int a,int b,float radius,bool aligned){
    for(int i=int(p.x.l)/side;i<=min(int(p.x.h),8191)/side;i++)
    for(int k=int(p.z.l)/side;k<=min(int(p.z.h),8191)/side;k++){
        I h=heights[i][k].y;
        I y=lift::clip(p.y,prior(i,k));
        if(y.l>y.h)continue;
        if(y.h<=h.l+100.f)y.h=min(y.h,h.h-78.f);
        if(int(y.l)>=h.h-78.f)y.l=max(y.l,nextafterf(h.l+100.f,INFINITY));
        if(y.l>y.h)continue;
        Step u{lift::clip(p.x,{float(i*side),float(i*side+side)}),y,
               lift::clip(p.z,{float(k*side),float(k*side+side)})};
        if(nearSupport(u,a,b,radius,aligned))return true;
    }
    return false;
}
bool supported(Step p){
    pre(p,60,50);pre(p,30,24);
    p.x=p.x+I(-100,100);p.z=p.z+I(-100,100);p.y=p.y+I(-1,1);
    pre(p,30,24);pre(p,60,50);
    for(int f:supports(p,false)){
        auto &t=ts[f];
        for(int x=int(p.x.l);x<=int(p.x.h);x++)
        for(int z=int(p.z.l);z<=int(p.z.h);z++)
            if(t.contains(x,z)&&p.y.meets(t.floor(x,z)))return true;
    }
    return false;
}
// The inner edge of 1597 is D = 533(X-4860) + 331(Z-5748) = 0.
// In this area all possible horizontal air/body pushes have nonpositive
// components. Track the sharp fractional-cell bound instead of replacing
// the slanted edge by the corner of a tile.
void nonpositive(Step p){
    assert(0<p.x.l&&p.x.h<8191&&0<p.z.l&&p.z.h<8191);
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int k=cell(int(p.z.l));k<=cell(int(p.z.h));k++)
    for(auto t:grid[i+dim*k].w){
        if(t->low>p.y.h+150||t->high<p.y.l+30)continue;
        assert(t->x<=0&&t->z<=0);
    }
}
int distance(int x,int z){return 533*(x-4860)+331*(z-5748);}
void edge1597(Step p,int a,int b){
    int d=-1000000;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
        if(distance(x+1,z+1)<=d)continue;
        I s=lift::clip(p.y,prior(x/side,z/side));
        if(s.l>s.h)continue;
        float y;int f=floorAt(x,s.l,z,y);assert(f);
        // If the first covering floor is eligible throughout the slab,
        // a drop must be possible at its highest Y. Otherwise allow it.
        for(auto t:grid[box(x,z)].f)if(t->contains(x,z)){
            if(t->id!=f||s.h>y+100.f)d=distance(x+1,z+1);
            break;
        }
    }
    // Even at the minimum allowed speed and allowing .002 units of
    // per-coordinate error per quarter, can D reach the triangle?
    for(int q=1;q<=4;q++){
        int hi=-65536;
        for(int t=a&~15;t<=b;t+=16){
            double gain=533.*sn(t)+331.*cs(t);
            if(d+q*(max(287.*gain,385.*gain)/4+864*.002)>=0)hi=min(b,t+15);
        }
        printf("edge1597 D<=%d q%d yaw<=%d\n",d,q,hi);
    }
}
void partition(Group &g,int size){
    auto &t=ts[g.id];int count=0;
    for(int x=g.x;x<=g.X;x+=size)for(int z=g.z;z<=g.Z;z+=size){
        Step p=none;
        for(int u=x;u<=g.X&&u<x+size;u++)for(int v=z;v<=g.Z&&v<z+size;v++){
            if(!t.contains(u,v))continue;
            if(g.id==1597)assert(distance(u,v)>=0);
            float h=t.floor(u,v);
            if(h<g.lo||h>g.hi)continue;
            float y=h;
            for(int i=0;i<g.n;i++)for(int q=0;q<4;q++)y+=.25f*max(-75.f,2.f*g.j-4*i);
            if(y< -1919.165771484375f||y> -1904.8060302734375f)continue;
            add(p,{{float(u),float(u+1)},h,{float(v),float(v+1)}});count++;
        }
        if(p.y.h>=p.y.l)g.tiles.push_back(p);
    }
    assert(count==g.count);
}
struct Vectors {
    I dx[4]={0,0,0,0},dz[4]={0,0,0,0};
    Vectors(int a,int b,int n,int j,I filter) {
        for(int k=0;k<j;k++){
            I x=nil,z=nil;
            for(int t=(a-513*k)&~15;t<=b+513*k;t+=16){
                int d=max({0,t+23721,-23728-t-15}),m=n+k;
                I s(target+max(-.16f*m,-1.16f*m+d/256.f)-.01f,
                    target+min(2.86f*m,3.092f*m-7.f*d/4096.f)+.01f);
                s=lift::clip(s,filter+I(-.16f*k,2.86f*k));
                if(s.l>s.h)continue;
                x=hull(x,s*sn(t));z=hull(z,s*cs(t));
            }
            dx[k]=x*.25f+pad;dz[k]=z*.25f+pad;
        }
    }
};
int check(Step &p,const Vectors &vs,int age,int q,bool edge,bool remote=false){
    if(!remote)p.y=p.y+I(-79.05f,.02f);
    for(int j=age;j>=1;j--){
        int k=age-j;
        if(vs.dx[k].l>vs.dx[k].h)return 0;
        for(int i=0;i<(k?4:q);i++){
            if((k||i)&&!clear(p,0))return 1;
            pre(p,30,50);if(edge)nonpositive(p);
            pre(p,150,50);if(edge)nonpositive(p);
            p.x=p.x-vs.dx[k];p.z=p.z-vs.dz[k];
            p.y=lift::undoY(p.y,float(1-j));
        }
        pre(p,30,24);if(edge)nonpositive(p);
        pre(p,60,50);if(edge)nonpositive(p);
    }
    if(!clear(p,100,!remote))return 2;
    if(!remote&&!supported(p))return 3;
    return 4;
}
struct Result {
    int c[5]{},qs=0; Step box=none,src=none;
    I yaw=nil;
};
void refine(const Group &g,Step t,int a,int b,I speed,int q,Result &r,int depth){
    Step p=t;
    Vectors vs(a,b,g.n,g.j,speed);
    int k=check(p,vs,g.j,q,g.id==1597);
    if(k==4&&g.j==4&&!compatible(p,a-513*g.j,b+513*g.j,min(100.f,(speed.h+2.86f*g.j)/4+.05f),alignGround))k=3;
    if(k!=4||!depth){
        r.c[k]++;
        if(k==4){
            r.qs|=1<<(q-1);add(r.box,t);add(r.src,p);r.yaw=hull(r.yaw,{float(a),float(b)});
        }
        return;
    }
    if(speed.w()>16&&speed.w()>(b-a)/27.f){
        float m=(speed.l+speed.h)*.5f;
        refine(g,t,a,b,{speed.l,m},q,r,depth-1);
        refine(g,t,a,b,{m,speed.h},q,r,depth-1);
    }else if(b-a>=256){
        int m=a+(b-a)/2;
        refine(g,t,a,m,speed,q,r,depth-1);
        refine(g,t,m+1,b,speed,q,r,depth-1);
    }else{
        Step u=t;
        if(t.x.w()>t.z.w())t.x.h=u.x.l=(t.x.l+t.x.h)*.5f;
        else t.z.h=u.z.l=(t.z.l+t.z.h)*.5f;
        refine(g,t,a,b,speed,q,r,depth-1);
        refine(g,u,a,b,speed,q,r,depth-1);
    }
}
void solve(Group &g,int span,int batch,int depth){
    partition(g,span);Result r;
    int low=g.bins.front().first,high=g.bins.back().second;
    for(int a=low;a<=high;a+=batch){
        int b=min(high,a+batch-1);
        for(auto &t:g.tiles)for(int q=1;q<=4;q++){
            refine(g,t,a,b,{287,385},q,r,depth);
        }
    }
    #pragma omp critical
    {
        printf("%d j%d n%d %d",g.id,g.j,g.n,g.count);
        for(int c:r.c)printf(" %d",c);
        printf(" Q%x",r.qs);
        if(r.qs){
            printf(" yaw %.0f %.0f",r.yaw.l,r.yaw.h);
            r.box.show();printf(" launch");r.src.show();
        }
        puts("");fflush(stdout);
        if(g.id==1597&&r.qs)edge1597(r.src,int(r.yaw.l),int(r.yaw.h));
    }
}
}
#ifndef PSS_LEAD19_LIBRARY
int main(int argc,char **argv){
    assert(argc>=5);setup();
    using namespace cover;
    alignGround=argc<8||atoi(argv[7]);
    vector<Group> all;
    ifstream in(argv[1]),bin(argv[2]);string line;
    while(getline(in,line)){
        Group g;
        if(sscanf(line.c_str(),"cell %d %d %d %d %d %d %d %f %f %d",
           &g.j,&g.n,&g.id,&g.x,&g.X,&g.z,&g.Z,&g.lo,&g.hi,&g.count)==10)all.push_back(g);
    }
    while(getline(bin,line)){
        int f,j,n,a,b;
        if(sscanf(line.c_str(),"bin %d %d %d %d %d",&f,&j,&a,&b,&n)==5)
            for(auto &g:all)if(g.j==j&&g.n==n&&g.id==f)g.bins.push_back({a,b});
    }
    all.erase(remove_if(all.begin(),all.end(),[](const Group &g){return g.bins.empty();}),all.end());
    int count=0;
    for(auto &g:all)count+=g.count;
    assert(all.size()==19&&count==465250);
    prepare();
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(all.size());i++)if(argc<=6||all[i].id==atoi(argv[6]))
        solve(all[i],atoi(argv[3]),atoi(argv[4]),argc>=6?atoi(argv[5]):(all[i].j==4?13:6));
}
#endif
