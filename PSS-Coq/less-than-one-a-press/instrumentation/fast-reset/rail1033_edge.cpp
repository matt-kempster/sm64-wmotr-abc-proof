// Sweep the last ground quarters instead of granting free launch
// height. Everything after takeoff gets the same relaxed controls.
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
#define RAIL1033_GROUND_LIBRARY
#include "rail1033_ground.cpp"
namespace edge1033 {
using namespace ground1033;
using namespace launch1585;
vector<Tile> supports[K*K];
long long overflow=0;
bool walls(Step &p,float dy,float r){
    crop(p);if(!valid(p))return true;
    Step bound=none;
    twin::Side paths[128];
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
        bool free=true;
        int n=twin::hits({p.x,p.y+dy,p.z},r,grid[i+dim*j].w,
                         {{-30000,30000},0,{-30000,30000}},paths,free);
        if(n<0){overflow++;return false;}
        if(free)unite(bound,p);
        for(int k=0;k<n;k++)unite(bound,{paths[k].x,p.y,paths[k].z});
    }
    p=bound;return true;
}
// The rotation changes squared length by at most .00264 of
// the original (plus rounding). Enclose normalization by [0.99,1.01].
// Allow every PSS loss and the whole range of lateral stick.
I scale(I x,float a,float b){return hull(x*a,x*b);}
I slack(I x,float r){return x+I(-r,r);}
pair<I,I> velocity(M a){
    auto &t=ts[a.f];
    float g=10.f*sqrtf(t.x*t.x+t.z*t.z);
    auto component=[&](float u,float d){
        return slack(a.s*u,10.f*fabsf(d)+.002f);
    };
    I x=component(sn(a.a),cs(a.a)),z=component(cs(a.a),sn(a.a));
    x=x+scale(z,-.05001f,.05001f);
    z=z-scale(x,-.05001f,.05001f);
    auto speed=[&](I v,float dir){
        return scale(slack(scale(v,.99f,1.01f)+scale(I(g*dir),.49f,1.f),.01f),.85f,1.f);
    };
    return {speed(x,sn(t.ang)),speed(z,cs(t.ang))};
}
// For fixed X,Z, the first triangle accepted at the lowest Y stays
// eligible at every greater Y. Any earlier triangle that becomes
// eligible must be higher. Test every truncated column to certify
// that even the largest Y in the box cannot clear the road.
bool supported(Step p){
    if(p.x.w()*p.z.w()>65536)return false;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        float h;
        if(!floorAt(float(x),p.y.l,float(z),h)||p.y.h>h+100.f)return false;
    }
    return true;
}
I heights(M a,bool detail,bool everyColumn=false,Step *takeoff=nullptr){
    Step p={a.x,a.y,a.z};
    auto [vx,vz]=velocity(a);
    I normal=ts[a.f].y;
    I result=late::empty;
    for(int q=1;q<=4;q++){
        auto delta=[&](I v){return slack(scale(v*.25f,normal.l,normal.h),.002f);};
        p.x=p.x+delta(vx);p.z=p.z+delta(vz);
        if(!walls(p,30,24)||!walls(p,60,50))return I(-8192,8192);
        crop(p);if(!valid(p))break;
        bool safe=true;
        Step next=none;normal=late::empty;
        for(int i=pos(int(p.x.l));i<=pos(int(p.x.h));i++)
        for(int j=pos(int(p.z.l));j<=pos(int(p.z.h));j++){
            auto h=top[i*K+j];
            if(h.count!=S*S||h.lo<p.y.h-99||h.hi>p.y.l+76)safe=false;
            if(q==4)continue;
            for(auto [id,s]:supports[i*K+j]){
                s.x=clip(s.x,p.x);s.z=clip(s.z,p.z);
                s.y=clip(s.y,p.y+I(-100.01f,79.01f));
                if(valid(s)){
                    unite(next,s);normal=hull(normal,ts[id].y);
                }
            }
        }
        if(!safe&&everyColumn)safe=supported(p);
        if(detail){
            printf("  Ground quarter %d, drop possible %d, start Y [%.6f, %.6f]\n",q,!safe,p.y.l,p.y.h);
        }
        if(!safe){
            result=hull(result,p.y);
            if(takeoff)unite(*takeoff,p);
        }
        if(!valid(next))break;
        p=next;
    }
    return result;
}
// The speed-component tradeoff on the FIRST slope. Give up to the
// entire downhill force. Norm of the steered unit direction minus
// (sin,cos) is < .11 even with the extra perpendicular component.
int first(M m){
    const auto &t=ts[m.f];
    float g=10.f*sqrtf(t.x*t.x+t.z*t.z);
    assert(239<=m.s&&m.s<=401&&g<=10.01f);
    double dot=double(sn(m.a))*sn(t.ang)+double(cs(m.a))*cs(t.ang);
    double gain=max(0.,double(g)*(dot+.111))+double(g)*g/450;
    return ground1033::milli(m.s)+250+min(ground1033::milli(g),int(ceil(1000*gain)));
}
constexpr int threshold=297000;
struct Score{
    int n=0,v=threshold,idx=0,t=0;
    long long rows=0;
    M m{};string src;
    void check(const Record&r,M p,int j,int moves,int ceil){
        rows++;
        if(ceil>v){n=moves;v=ceil;m=p;t=j;src=r.src;idx=r.id;}
    }
    int print(int yaw)const{
        int hi=min(yaw+127,ground1033::Exit::center+2048);
        int gain=yaw< -14500?2400:ground1033::Exit::projection(yaw,hi).second;
        printf("%d %d %lld %d %d",yaw,hi,rows,v,v+gain+30);
        if(n){printf(" %d %s %d %d",n,src.c_str(),idx,t);m.print();}
        puts("");
        return v+gain+30;
    }
};
void prepare(){
    setup();launch1585::build();
    for(auto &s:tiles){
        // Tiles include endpoints belonging to adjacent bins.
        int x=pos(int((s.b.x.l+s.b.x.h)*.5f)),z=pos(int((s.b.z.l+s.b.z.h)*.5f));
        for(int i=max(0,x-1);i<=min(K-1,x+1);i++)for(int j=max(0,z-1);j<=min(K-1,z+1);j++)
            if(range(i).meets(s.b.x)&&range(j).meets(s.b.z))
                supports[i*K+j].push_back(s);
    }
}
void survey(const char *where){
    prepare();
    ground1033::Exit e;e.setup();assert(reverseCheck()>0);
    for(int n=1;n<limit;n++)
        for(int k=0;k<=min(513*n,32768);k++)cost[n].push_back(boost(n,k)-1347*n);
    filesystem::current_path(where);
    auto records=readStarts();assert(records.size()==402571);
    const int span=2048;
    int ends=0,active=0,any=0;
    Score score[2*span/128+1];
    for(auto &b:records){
        M m=b.m;
        for(int t=b.t+1;t<=3795&&abs(m.s)>=240;t++){
            if(frame(m)<0)break;
            ends++;
            if(m.s<0)continue;
            int dist=abs(int(s16(m.a-ground1033::Exit::center)));
            int turn=max(0,dist-span-512);
            int n=max({1,(turn+512)/513,int(lower_bound(e.ceiling+1,e.ceiling+limit+1,m.y)-e.ceiling)});
            if(n>=limit||m.y<e.bottom[n])continue;
            M q=m;
            wall(q.x,q.y+60,q.z,50,0);
            wall(q.x,q.y+30,q.z,24,0);
            float h;int f=floorAt(q.x,q.y,q.z,h);assert(f);q.f=f;
            int launch=first(q);
            bool checked=false;
            I drop=late::empty;
            for(;n<limit&&m.y>=e.bottom[n];n++){
                if(launch+cost[n][turn]<=threshold)continue;
                if(!checked){
                    checked=true;active++;
                    bool detail=b.src=="side1026/walk"&&b.id==3548&&t==3690;
                    if(detail)printf("Upper envelope source %s %d sample %d, initial speed %.6f, slide ceiling %.3f\n",b.src.c_str(),b.id,t,q.s,launch/1000.);
                    drop=heights(q,detail);
                    if(drop.l>drop.h)break;
                    any++;
                }
                // Remove the ground slack from the broad height test.
                if(drop.h<e.bottom[n]+236 || drop.l>e.ceiling[n]-299)continue;
                for(int i=0;i<2*span/128+1;i++){
                    int a=ground1033::Exit::center-span+128*i,bend=min(a+127,ground1033::Exit::center+span);
                    int yaw=ground1033::Exit::center+int(s16(m.a-ground1033::Exit::center));
                    int k=max(0,min({abs(int(s16(m.a-a))),abs(int(s16(m.a-bend))),
                             yaw>=a&&yaw<=bend?0:32768})-512);
                    if(k<=513*n&&launch+cost[n][k]>threshold)
                        score[i].check(b,m,t,n,launch+cost[n][k]);
                }
            }
        }
    }
    printf("Archive endpoints %d, candidate rows %d, possible drop %d, fallbacks %lld\n",ends,active,any,overflow);
    printf("landing_lo landing_hi pairs_above_297 landing_bound_milli exit_bound_milli moves source row sample x y z speed yaw floor\n");
    int land=0,exact=0,wide=0;
    for(int i=0;i<2*span/128+1;i++){
        int a=ground1033::Exit::center-span+128*i,bend=min(a+127,ground1033::Exit::center+span);
        int out=score[i].print(a);
        if(a<=-13857&&bend>=-13872)land=max(land,score[i].v);
        if(a<=ground1033::Exit::hi&&bend>=ground1033::Exit::lo)exact=max(exact,out);
        wide=max(wide,out);
    }
    printf("Landing bin ceiling %d, exact exit facing ceiling %d, +/-1536 exit facing ceiling %d (thousandths)\n",land,exact,wide);
    assert(ends==27125855&&overflow==0&&land<301080&&wide<302000);
}
}
#ifndef RAIL1033_EDGE_LIBRARY
int main(int argc,char**argv){
    if(argc!=2)return 2;
    edge1033::survey(argv[1]);
}
#endif
