// Inner rebound boxes for the aimed landing. Full relative stick directions
// in the static calculator, binary32 coordinates and no supplied changes
// after the start. No camera, object interactions or controller reachability.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use checked assertions and ordinary binary32 arithmetic."
#endif
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"

namespace forward19 {
constexpr float tx=1494, tz=-2786, tv=291.265625f;
constexpr int ta=-23216;
struct Plan19 {
    M m{};
    int age=0, n=0, q=0, first=0, split=0, last=0;
    int stick(int j) const {return j<=split ? first : last;}
};

vector<Plan19> load(const char *path){
    ifstream f(path);string s;
    assert(f && getline(f,s));
    vector<Plan19> rows;
    while(getline(f,s)){
        Plan19 p; M &m=p.m;
        assert(sscanf(s.c_str(),"%d,%d,%f,%f,%f,%f,%d",&m.f,&p.age,&m.x,&m.y,&m.z,&m.s,&m.a)==7);
        rows.push_back(p);
    }
    assert(rows.size()==18);
    rows.push_back({{4573.7959f,-403.501831f,5935.43066f,305.363312f,32573,1601},2});
    return rows;
}

// Read the aimed group only. The JP witness is already row 19.
vector<Plan19> extra(const char *path,const Plan19& jp){
    ifstream f(path);assert(f);
    string s;int group=0,skipped=0;
    vector<Plan19> rows;
    set<tuple<int,float,float,float,int>> seen;
    while(getline(f,s)){
        if(s.rfind("trials ",0)==0){group++;continue;}
        Plan19 p;M &m=p.m;
        if(group!=1||sscanf(s.c_str(),"contact %d %d %f %f %f %d",
           &m.f,&p.age,&m.x,&m.z,&m.s,&m.a)!=6||m.f!=1601)continue;
        assert(seen.emplace(p.age,m.x,m.z,m.s,m.a).second);
        if(p.age==jp.age && m.x==jp.m.x && m.z==jp.m.z && m.s==jp.m.s && m.a==jp.m.a){
            skipped++;continue;
        }
        m.y=ts[m.f].floor(m.x,m.z);
        rows.push_back(p);
    }
    assert(group==2 && skipped==1 && rows.size()==22);
    return rows;
}

// Recover the two-heading schedules with the same inverse as spent1541check.
void schedules(vector<Plan19>& rows){
    for(auto [n,q]:{pair{30,2},pair{30,3},pair{30,4},pair{31,1},pair{31,2}})
    for(int split=0;split<=n;split++)
    for(int d=0;d<=32768;d+=512)for(int e=0;e<=32768;e+=256){
        float x=tx,z=tz,s=tv;
        int yaw=ta; bool ok=true;
        for(int j=n+1;j>0;j--){
            int a=j<=split?d:e;
            for(int k=j==n+1?q:4;k>0;k--){
                x-=s*sn(yaw)*.25f;z-=s*cs(yaw)*.25f;
            }
            float w=512.f*sn(a);
            int old=s16(yaw-int(w));
            if(s16(int(old+w))!=yaw)old=s16(old-1);
            if(s16(int(old+w))!=yaw)old=s16(old+2);
            if(s16(int(old+w))!=yaw){ok=false;break;}
            yaw=old;s=(s+1-1.5f*cs(a))+.35f;
        }
        if(!ok)continue;
        for(auto &p:rows){
            auto m=p.m;
            if(x==m.x && z==m.z && s==m.s && yaw==m.a && !p.n){
                p.n=n;p.q=q;p.first=d;p.split=split;p.last=e;
            }
        }
    }
    for(auto &p:rows){
        M &m=p.m;float h;
        assert(p.n && floorAt(m.x,m.y,m.z,h)==m.f && h==m.y);
        Air r{m};r.t=r.bounce=p.age;r.vy=2*p.age;
        for(int j=1;j<=p.n;j++)assert(r.test(p.stick(j))==1);
        assert(r.test(p.last)==-3 && r.m.f==1541);
        assert(r.m.x==tx && r.m.z==tz && r.m.s==tv && r.m.a==ta);
        assert(stage({{r.m.x,r.m.z,r.m.s,0,r.m.a,-3376},18,13344,11760,7904,12240},ideal)==5);
    }
}

using ExitKey=tuple<float,float,float,float,int,int>;
ExitKey key(M m){return {m.x,m.y,m.z,m.s,m.a,m.f};}

// Check the BBMaths low ground-pound cuboid and all ten rises, including
// the static roof and the temporary box roof tests from box_star.cpp.
bool pickup(M m){
    if(m.x< -6467.7314453125f||m.x> -6302.2685546875f||
       m.z<5687.2685546875f||m.z>5852.7314453125f||m.y< -4424||m.y>=-4370)return false;
    float h;
    if(!floorAt(m.x,m.y,m.z,h)||h>=m.y)return false;
    int k=overlap(m);
    if(k<1||k>3)return false;
    float roof=ceiling(m.x,m.z,h);
    for(int i=1;i<=10;i++){
        m.y+=22-2*i;
        if(m.y+160>=roof||(i<=k+2&&m.y+160>=-4140))return false;
    }
    return m.y+160>=-4165 && m.y<=-4115;
}

bool onward(M out){
    Air r{out};
    for(int j=1;j<=56;j++){
        int a=r.test(j<=18?13344:j<=40?11760:7904);
        if(j==40 ? (a!=2||r.m.f!=1585) : a!=1)return false;
    }
    return r.test(7904)==3&&live(r.m.f)&&freefall(r,12240,ideal,false)&&pickup(r.m);
}

// Every binary32 pair in this square. Reuse identical post-launch states.
// Air depends only on the six fields of M. The timer and bounce reset to 0.
void suffix(){
    long long failed=0;
    set<ExitKey> reached;
    #pragma omp parallel num_threads(4) reduction(+:failed)
    {
        set<ExitKey> local;
        #pragma omp for schedule(dynamic,32)
        for(int i=-8192;i<=8192;++i)for(int j=-4096;j<=4096;++j){
            float x=tx+i/8192.f,z=tz+j/4096.f,h;
            Exit out; Contacts c;
            if(floorAt(x,-1942,z,h)!=1541 || Seed{x,z,tv,0,ta,-3376}.launch(out,c)<=0){
                failed++;
                continue;
            }
            if(local.insert(key(out.end)).second)assert(onward(out.end));
        }
        #pragma omp critical
        reached.insert(local.begin(),local.end());
    }
    fprintf(stderr,"1541 landing square %lld fails %lld distinct exits %zu\n",
            16385LL*8193,failed,reached.size());
    assert(!failed);
}

// Check one launch patch at a time. X and Z are independent intervals;
// Y is single-valued once the initial integer floor cell is fixed.
struct Range {float l,h;};
struct Patch {Range x,z;float y;};
vector<Range> cells(Range a){
    assert(a.l>0);
    vector<Range> parts;
    for(int v=int(a.l);v<=int(a.h);v++)
        parts.push_back({max(a.l,float(v)),min(a.h,nextafterf(float(v+1),-INFINITY))});
    return parts;
}

// If a wall might be touched, decline the patch. No inverse or approximation
// of a wall push is used. At fixed Y each edge expression is monotone in p.
bool clearWalls(Patch p,float dy,float radius){
    float y=p.y+dy;
    for(int i=cell(p.x.l);i<=cell(p.x.h);i++)
    for(int k=cell(p.z.l);k<=cell(p.z.h);k++)
    for(auto t:grid[i+dim*k].w){
        if(y<t->low||y>t->high)continue;
        auto dist=[&](float x,float z){return t->x*x+t->y*y+t->z*z+t->o;};
        float low=dist(t->x<0?p.x.h:p.x.l,t->z<0?p.z.h:p.z.l);
        float high=dist(t->x<0?p.x.l:p.x.h,t->z<0?p.z.l:p.z.h);
        if(low>radius || high< -radius)continue;
        Range u=t->proj?Range{-p.z.h,-p.z.l}:p.x;
        bool outside=false;
        for(int j=0;j<3;j++){
            auto fails=[&](float v){
                float d=(t->h[j]-y)*t->du[j]-(t->u[j]-v)*t->dh[j];
                return t->pos?d>0:d<0;
            };
            if(fails(u.l)&&fails(u.h)){outside=true;break;}
        }
        if(!outside)return false;
    }
    return true;
}

enum Query { Before, Flying, Landing };
bool floors(Patch p,Query mode,int t){
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        float h;int f=floorAt(x,p.y,z,h);
        if(!f)return false;
        if(mode==Before){
            if(t>30 && p.y-h>500.f)return false;
        }else{
            if(max(p.y,h)+160.f>=ceiling(x,z,h))return false;
            if(mode==Landing ? (p.y>h || f!=1541) : p.y<=h)return false;
        }
    }
    return true;
}

// All values in a cell have the same Y, velocity, action and timer here.
// The component additions round monotonically, so exact endpoint images
// enclose every intervening binary32 point.
bool flight(const Plan19& p,Patch a){
    float s=p.m.s,vy=2*p.age;
    int yaw=p.m.a;
    for(int j=1;j<=p.n+1;j++){
        if(!clearWalls(a,60,50)||!clearWalls(a,30,24)||!floors(a,Before,p.age+j))return false;
        int d=p.stick(j);
        s-=.35f;s+=1.5f*cs(d);s-=1.f;
        yaw=s16(int(yaw+512.f*sn(d)));
        float dx=.25f*(s*sn(yaw)),dz=.25f*(s*cs(yaw));
        for(int q=1;q<=4;q++){
            a.x.l+=dx;a.x.h+=dx;
            a.z.l+=dz;a.z.h+=dz;
            a.y+=.25f*vy;
            bool last=j==p.n+1&&q==p.q;
            if(!clearWalls(a,150,50)||!clearWalls(a,30,50)||
               !floors(a,last?Landing:Flying,p.age+j))return false;
            if(last)return s==tv&&yaw==ta&&a.x.l>=tx-1&&a.x.h<=tx+1&&
                           a.z.l>=tz-1&&a.z.h<=tz+1;
        }
        vy=max(-75.f,vy-4.f);
    }
    return false;
}

struct PatchBox {Range x,y,z;};
bool boxPass(const Plan19& p,Range x,Range z,PatchBox& result){
    result={x,{1e9f,-1e9f},z};
    for(auto a:cells(x))for(auto b:cells(z)){
        int f=p.m.f;
        float y=ts[f].floor(a.l,b.l),h;
        if(floorAt(a.l,y,b.l,h)!=f || y!=h || y+160>=ceiling(a.l,b.l,h))return false;
        if(!flight(p,{a,b,y}))return false;
        result.y.l=min(result.y.l,y);
        result.y.h=max(result.y.h,y);
    }
    return true;
}
long long size(Range a) {
    uint32_t lo,hi;memcpy(&lo,&a.l,4);memcpy(&hi,&a.h,4);
    return hi-lo+1LL;
}

// Independent check through the ordinary point methods at all corners
// of every constituent floor cell, including both sides of each integer.
bool point(const Plan19& p,float x,float z){
    M m=p.m;
    m.x=x;m.z=z;m.y=ts[m.f].floor(x,z);
    if(floorAt(x,m.y,z,m.y)!=m.f)return false;
    Air r{m};r.t=r.bounce=p.age;r.vy=2*p.age;
    for(int j=1;j<=p.n;j++)if(r.test(p.stick(j))!=1)return false;
    if(r.test(p.last)!=-3 || r.m.f!=1541 || r.m.s!=tv || r.m.a!=ta)return false;
    return stage({{r.m.x,r.m.z,tv,0,ta,-3376},18,13344,11760,7904,12240},ideal)==5;
}

void boxes(const vector<Plan19>& rows,int i){
    puts("id,floor,age,speed,yaw,vy,xlo,xhi,ylo,yhi,zlo,zhi,pairs,first,split,last,full_updates,landing_q");
    for(auto &p:rows){
        PatchBox b;
        auto test=[&](float a,float c,float d,float e){
            PatchBox trial;
            if(!boxPass(p,{p.m.x-a,p.m.x+c},{p.m.z-d,p.m.z+e},trial))return false;
            b=trial;
            return true;
        };
        assert(test(0,0,0,0));
        if(!test(1,1,1,1)){
            // Grow each face around the witness in descending powers of two.
            float v[4]={};
            for(float step=1;step>=1.f/4096;step*=.5f)for(auto &side:v){
                if(side+step>1)continue;
                side+=step;
                if(!test(v[0],v[1],v[2],v[3]))side-=step;
            }
        }
        auto m=p.m;
        assert(size(b.x)>1 && size(b.z)>1);
        for(auto a:cells(b.x))for(auto c:cells(b.z))
            for(float x:{a.l,a.h})for(float z:{c.l,c.h})assert(point(p,x,z));
        for(float x:{m.x-1,m.x+1})for(float z:{m.z-1,m.z+1})
            if(!point(p,x,z))
                fprintf(stderr,"row%d full square corner missed %.9g %.9g\n",i+1,x,z);
        printf("%d,%d,%d,%.9g,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%lld,%d,%d,%d,%d,%d\n",
               ++i,m.f,p.age,m.s,m.a,2*p.age,b.x.l,b.x.h,b.y.l,b.y.h,b.z.l,b.z.h,
               size(b.x)*size(b.z),p.first,p.split,p.last,p.n,p.q);
        fflush(stdout);
    }
}
}
int main(int argc,char** argv){
    assert(argc==2||argc==3);init();indexCeilings();
    auto rows=forward19::load(argv[1]);
    if(argc==3)rows=forward19::extra(argv[2],rows.back());
    forward19::schedules(rows);
    forward19::boxes(rows,argc==3?19:0);
    forward19::suffix();
}
