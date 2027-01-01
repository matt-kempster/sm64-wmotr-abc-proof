// Complete positive ground bins not covered by t11_bins.cpp. Only the
// single-flight, 1033 departure at speeds below the known finish.
#define T11_TRADE_LIBRARY
#include "t11_trade.cpp"

namespace gains {
using namespace lip;
constexpr float ceilingIn=269.956878662109375f;
const float upper=nextafterf(ceilingIn,0.f);
constexpr float floorIn=256.3089599609375f;
constexpr double prior=256.19863;
struct Envelope {
    int hits=0;
    B x=0,y=0,z=0,v=0,a=0;
    void add(B X,B Y,B Z,B V,B A){
        if(!hits++){x=X;y=Y;z=Z;v=V;a=A;return;}
        x=x.join(X);y=y.join(Y);z=z.join(Z);v=v.join(V);a=a.join(A);
    }
    void show(){
        printf("leaves %d X [%.9f,%.9f] Y [%.9f,%.9f] Z [%.9f,%.9f] launch [%.9f,%.9f] yaw [%.0f,%.0f]\n",hits,x.l,x.h,y.l,y.h,z.l,z.h,v.l,v.h,a.l,a.h);
    }
};
Envelope E;
void (*columns)(State,Position,Position,B,B,B)=nullptr;
float widthX=1.5f,widthZ=1.f;
int visits=0;
// Every ordinary landing needs three supporting quarters and no wall.
// Under that condition enclose every takeoff still eligible. Extra
// floor choices at q4 are admitted to keep an outer approximation.
bool accepted(State p){
    auto [vx,vz]=p.slide();
    B v=norm(vx,vz);
    if(v.h<prior)return true;
    if(vx.h>=0||vz.l<=0||vz.h>=-vx.h)return false;
    auto a=[](float z,float x){return float(clamp(int(angle(z,x)),start.a-512,start.a+512));};
    B yaw{a(vz.l,vx.l),a(vz.h,vx.h)};
    auto pos=patch();
    B slope=ts[1033].y;
    B priorY=0;
    for(int q=1;q<=4;q++){
        Position u{pos.x+mul(slope,vx*.25f),pos.y,pos.z+mul(slope,vz*.25f)};
        if(u.x.h-u.x.l>widthX||u.z.h-u.z.l>widthZ)return false;
        bool any=false,exit=false;
        B height=0,normal=0;
        for(int x=int(u.x.l);x<=int(u.x.h);x++)
        for(int z=int(u.z.l);z<=int(u.z.h);z++){
            float h,g;
            int id=floorAt(x,u.y.l,z,h),id2=floorAt(x,u.y.h,z,g);
            if(!id||id!=id2)return false;
            if(u.y.h>h+100.f)exit=true;
            if(u.y.l>h+100.f)continue;
            height=any?height.join(h):B(h);
            normal=any?normal.join(ts[id].y):B(ts[id].y);
            any=true;
        }
        if(q==4){
            if(exit){
                E.add(u.x,pos.y,u.z,v,yaw);
                if(columns)columns(p,pos,u,v,yaw,priorY);
            }
            return true;
        }
        if(!any)return true;
        priorY=pos.y;
        pos={u.x,height,u.z};slope=normal;
    }
    abort();
}
void project(State p){
    ++visits;
    if(accepted(p))return;
    auto [u,d,v]=p;
    float r=3*(u.h-u.l),s=.1f*u.h*v.h*min(1.f,(d.b-d.a)*.0016f),m=.08f*u.h*(v.h-v.l);
    float cut=(u.h+u.l)*.5f,half=(v.h+v.l)*.5f;
    if(r>=max(s,m)&&cut>u.l&&cut<u.h){
        project({{u.l,cut},d,v});project({{nextafterf(cut,INFINITY),u.h},d,v});return;
    }
    if(s>=m&&d.a<d.b){
        int k=(d.a+d.b)/2;
        project({u,dir(d.a,k),v});project({u,dir(k+1,d.b),v});return;
    }
    assert(half>v.l&&half<v.h);
    project({u,d,{v.l,half}});project({u,d,{nextafterf(half,INFINITY),v.h}});
}
// Allow undecided leaves. A surviving bin need not admit an exit,
// let alone a valid flight. Only entirely rejected bins are counted.
bool open(State p){
    ++nodes;
    auto [x,z]=p.slide();
    if(norm(x,z).h<trade::need||stays(p)){closed++;return false;}
    auto [u,d,v]=p;
    float cut=(u.h+u.l)*.5f,half=(v.h+v.l)*.5f;
    if(u.h-u.l<.001f&&v.h-v.l<.0001f)return true;
    if(3*(u.h-u.l)>.08f*u.h*(v.h-v.l)){
        return open({{nextafterf(cut,INFINITY),u.h},d,v})||open({{u.l,cut},d,v});
    }
    return open({u,d,{nextafterf(half,INFINITY),v.h}})||open({u,d,{v.l,half}});
}
void table(double need,float hi){
    trade::need=need;
    printf("launch requirement %.6f incoming through %.12f\n",need,hi);
    nodes=closed=0;
    int active=0,first=-1;
    for(int i=173;i<=2048;i++){
        if(i!=2048&&open({{floorIn,hi},dir(i,i),{0,1}})){
            active++;
            if(first<0)first=i;
        }else if(first>=0){
            printf("open bins %d..%d (+%d..+%d)\n",first,i-1,16*first,16*i-1);
            first=-1;
        }
    }
    printf("open %d of 1875 nodes %lld closed %lld\n",active,nodes,closed);
    if(active){
        record=285;
        trade::visit({{floorIn,hi},dir(173,2047),{0,1}});
        auto best=record;auto least=possible;
        auto q=start;q.s=best;
        auto p=least;auto v=slide303(q,16*p.d.a,p.mag.l);
        assert(p.speed.h==p.speed.l&&p.d.a==p.d.b&&p.mag.l==p.mag.h&&v.s>=need);
        printf("first %.15f bin %d magnitude %.9f launch %.12f",best,p.d.a,p.mag.l,v.s);
    }
    puts("");fflush(stdout);
}
}
#ifndef T11_GAINS_LIBRARY
int main(int argc,char**argv){
    assert(argc>1);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    lip::start=middle::cell(284);
    for(int j=0;j<1024;j++)assert(gArctanTable[j]<=gArctanTable[j+1]);
    using namespace gains;
    project({{floorIn,upper},dir(173,2047),{0,1}});
    E.show();printf("visited %d\n",visits);fflush(stdout);
    assert(E.hits>0&&E.x.l>=427.59&&E.x.h<=445.24&&E.y.l>=-2398.25&&
           E.y.h<=-2394.03&&E.z.l>=-5712.98&&E.z.h<=-5704.06&&
           E.a.l>=-13848&&E.a.h<=-13421&&E.v.h<=271.75);
    if(argc==2)table(prior,upper);
    float limit=upper;
    for(int j=2;j<argc;j++){
        if(argv[j][0]=='@'){
            limit=nextafterf(stof(argv[j]+1),0.f);
            assert(limit>=floorIn&&limit<=upper);
        }else table(stod(argv[j]),limit);
    }
}
#endif
