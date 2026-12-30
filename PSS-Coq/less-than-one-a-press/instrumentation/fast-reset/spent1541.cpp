// Inverse air-slide landing. A row is a necessary bound for a first
// rebound that leaves the next contact free to ground on floor 1541.
#define PIN_FEED_INVERSE_LIBRARY
#include "pin_feed_inverse.cpp"
namespace spent {
const Goal band{{{1489,1512},{-1965,-1940},{-2788,-2765}},
                 {288.390625f,292.f},0,-23632,-23201,true};
const Goal exact{{1505.00048828125f,{-1965,-1942.50f},-2785.99951171875f},
                  290.949981689453125f,0,-23584,-23584,true};
const Goal aimed{{1494,{-1965,-1942.60f},-2786},
                  291.265625f,0,-23216,-23216,true};

struct Region {
    Step p{{1e6,-1e6},{1e6,-1e6},{1e6,-1e6}};
    int count=0;
    void add(Step b) {
        p.x=hull(p.x,b.x); p.y=hull(p.y,b.y); p.z=hull(p.z,b.z);
        count++;
    }
};
struct Path {
    vector<I> dx,dz;
    explicit Path(Goal g):dx(67,0),dz(67,0){
        for(int k=0;k<=66;k++){
            dx[k]=travel(true,g,k,513*k);
            dz[k]=travel(false,g,k,513*k);
        }
    }
};
// Integer coordinates are truncated towards zero by floorAt. Keep
// closed endpoints at cell boundaries for both signs, including zero.
I cellRange(int i,I a){
    return {max(a.l,float(i-(i<=0))),min(a.h,float(i+(i>=0)))};
}
Region clip(Tri& t, Step p) {
    Region out;
    auto a=t.v[0],b=t.v[1],c=t.v[2];
    int xl=max(int(p.x.l),min({a.x,b.x,c.x})),xh=min(int(p.x.h),max({a.x,b.x,c.x}));
    int zl=max(int(p.z.l),min({a.z,b.z,c.z})),zh=min(int(p.z.h),max({a.z,b.z,c.z}));
    for(int x=xl;x<=xh;x++)for(int z=zl;z<=zh;z++)if(t.contains(x,z)){
        float h=t.floor(x,z);
        if(p.y.meets(h))out.add({cellRange(x,p.x),h,cellRange(z,p.z)});
    }
    return out;
}
struct Row{int age,n,q,id;Region region;};
// count every landing quarter separately, even if two boxes overlap.
bool invert(Goal g,const Path& path,int age,int n,int q,vector<Row>& rows){
    float lift=min(37.5f,2.f*age),last=max(-75.f,lift-4*n);
    Step p=g.p;
    // approach() checked the preceding quarter was above a road of
    // height >= -1939. The game snaps Y to support on the last quarter.
    p.y.l=-1939+last*.25f-.01f;
    if(p.y.l>p.y.h)return false;
    for(int k=0;k<=4*n+q;k++){
        // From 66 full moves on, the last 37 use terminal downward
        // speed and have the same compulsory timer checks. The residual
        // must be empty without looking any farther back.
        if(n==66&&k==4*37+q)abort();
        if(k>=q&&(k-q)%4==0){
            int prev=(k-q)/4;
            if(age+n-prev>=30){
                Step gap=p;gap.y=gap.y+I(-501,81);
                if(supports(gap,false).empty())return false;
            }
            if(!undo(p,30,24)||!undo(p,60,50))return false;
        }
        if(k==4*n+q)break;
        if(!undo(p,30,50)||!undo(p,150,50))return false;
        int prev=k<q?0:1+(k-q)/4;
        p.x=p.x-path.dx[prev];p.z=p.z-path.dz[prev];
        p.y=p.y-max(-75.f,lift-4*(n-prev))*.25f+I(-.002f,.002f);
    }
    p.y=p.y+I(-1,1);
    auto ids=supports(p,true);
    for(int id:ids){
        Region clipped=clip(ts[id],p);
        if(clipped.count)rows.push_back({age,n,q,id,clipped});
    }
    return !ids.empty();
}
void show(Step p){
    printf(" x[%.9g,%.9g] y[%.9g,%.9g] z[%.9g,%.9g]",p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
}
void run(Goal g){
    road();approach(g);
    Path path(g);
    int total=0,outer=0,live=0;
    vector<Row> rows[20];
    #pragma omp parallel for num_threads(3) schedule(dynamic) reduction(+:total,outer,live)
    for(int i=1;i<=19;i++)for(int n=0;n<=66;n++){
        if(min(37.5f,2.f*i)-4*n> -16)continue;
        for(int q=1;q<=4;q++){
            total+=n==66?100:1;
            size_t was=rows[i].size();
            outer+=invert(g,path,i,n,q,rows[i]);
            live+=was!=rows[i].size();
        }
    }
    Region all;map<int,Region> by;
    int cells=0;
    for(auto& group:rows)for(auto& row:group){
        auto [age,n,q,id,r]=row;
        printf("age %d n %d q %d floor %d cells %d",age,n,q,id,r.count);show(r.p);puts("");
        by[id].add(r.p);all.add(r.p);cells+=r.count;
    }
    for(auto [id,r]:by){
        printf("floor %d boxes %d",id,r.count);show(r.p);puts("");
    }
    printf("cases %d outer %d clipped %d boxes %d cells %d floors %zu",total,outer,live,all.count,cells,by.size());
    show(all.p);puts("");
}
} // namespace spent
int main(int argc,char**argv){
    setup();
    string mode=argc==2?argv[1]:"band";
    if(mode=="band")spent::run(spent::band);
    else if(mode=="exact")spent::run(spent::exact);
    else if(mode=="aimed")spent::run(spent::aimed);
    else return 1;
}
