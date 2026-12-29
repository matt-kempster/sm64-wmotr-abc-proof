// How high can floor-982 controller archives get while carrying the speed
// needed before an early bounce? Ground suffix uses motion.h.
#include "return_bank.h"
#define PSS_PIN_RETURN
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "turn-drop1191.cpp"
#pragma GCC diagnostic pop

constexpr int choices[]={1548,1549,1550,1552,1553,1597,1599,1601,1602,1606,1612,1614,1615,1619};
struct Peak {
    int index=0,t=0,q=0;
    M m{0,-9000,0,0,0,0};
    void show()const{printf("row %d t%d q%d",index,t,q);m.print();puts("");}
};
struct RangeTrack {
    Peak any,fast,pos,slide,high,region,road,deck;
    long long visits=0,corners=0,stopped=0,falls=0,ended=0;
    struct Stats{
        Peak peak,gate,possible,swift;
        float upper=0,allowed=0,admitted=0;
        int states=0,gates=0,downhill=0;
        void add(float v,bool can,bool facing,Peak r){
            states++;
            if(v>upper){upper=v;peak=r;}
            if(can){gates++;if(v>allowed){allowed=v;gate=r;}}
            if(facing){
                downhill++;
                if(abs(r.m.s)>abs(swift.m.s))swift=r;
            }
            if(facing&&v>admitted){admitted=v;possible=r;}
        }
        void combine(const Stats &other){
            downhill+=other.downhill;
            if(abs(other.swift.m.s)>abs(swift.m.s))swift=other.swift;
            states+=other.states;gates+=other.gates;
            if(other.upper>upper){upper=other.upper;peak=other.peak;}
            if(other.allowed>allowed){allowed=other.allowed;gate=other.gate;}
            if(other.admitted>admitted){admitted=other.admitted;possible=other.possible;}
        }
    };
    Stats low,center,upper;
    int i=0,t=0;
    void collect(int q,M m){
        visits++;
        if((q==0||q==5)&&m.y>=-1301){
            float x=m.x,z=m.z,h;
            wall(x,m.y+60,z,50,0);wall(x,m.y+30,z,24,0);
            int f=floorAt(x,m.y,z,h);
            assert(f&&abs(m.s)<400);
            if(f){
                auto &g=ts[f];
                bool can=g.y<.9998477f;
                bool facing=can&&abs(int(s16(g.ang-m.a)))<16384;
                float bound=abs(m.s)+10.f*sqrtf(g.x*g.x+g.z*g.z)+.25f;
                Peak row{i,t,q,{x,m.y,z,m.s,m.a,f}};
                low.add(bound,can,facing,row);
                if(m.y>=-1222)center.add(bound,can,facing,row);
                if(m.y>=-985)upper.add(bound,can,facing,row);
            }
        }
        if(m.y>any.m.y)any={i,t,q,m};
        if(abs(m.s)>=285&&m.y>fast.m.y)fast={i,t,q,m};
        if(m.s>=285&&m.y>pos.m.y)pos={i,t,q,m};
        if(abs(m.s)>=274&&m.y>slide.m.y)slide={i,t,q,m};
        if(m.y>=-1238&&abs(m.s)>abs(high.m.s))high={i,t,q,m};
        if(m.y>=-1001&&abs(m.s)>abs(region.m.s))region={i,t,q,m};
        if(m.y>=-1000&&m.z>=3600&&m.x>1455){
            corners++;
            if(abs(m.s)>abs(road.m.s))road={i,t,q,m};
        }
        if(m.y>=-950&&m.z>=4500&&m.s>deck.m.s)deck={i,t,q,m};
    }
    void step(int q,float x,float y,float z,int f,float,float){
        collect(q,{x,y,z,v,yaw,f});
    }
    float v;int yaw;
    void touch(int,float,int,float,float,float){}
    void line(int j,M m,int start,int limit){
        i=j;t=start;
        collect(0,m);
        for(t=start+1;abs(m.s)>=limit&&t<=4100;t++){
            v=m.s<0?m.s+1:m.s-1;yaw=m.a;
            int w=frame(m,*this);
            if(w==-1){falls++;return;}
            if(w<0){stopped++;return;}
            collect(5,m);
        }
        ended++;
    }
    void add(RangeTrack s){
        if(s.any.m.y>any.m.y)any=s.any;
        if(s.fast.m.y>fast.m.y)fast=s.fast;
        if(s.pos.m.y>pos.m.y)pos=s.pos;
        if(s.slide.m.y>slide.m.y)slide=s.slide;
        if(abs(s.high.m.s)>abs(high.m.s))high=s.high;
        if(abs(s.region.m.s)>abs(region.m.s))region=s.region;
        if(abs(s.road.m.s)>abs(road.m.s))road=s.road;
        if(s.deck.m.s>deck.m.s)deck=s.deck;
        low.combine(s.low);center.combine(s.center);upper.combine(s.upper);
        visits+=s.visits;corners+=s.corners;stopped+=s.stopped;falls+=s.falls;ended+=s.ended;
    }
};
template<class T>void screen(string name,const vector<T>& rows,int cut){
    RangeTrack stats;
    #pragma omp parallel num_threads(4)
    {
        RangeTrack local;
        #pragma omp for schedule(dynamic,128)
        for(int i=0;i<int(rows.size());i++)local.line(i,rows[i].m,rows[i].t,cut);
        #pragma omp critical
        stats.add(local);
    }
    printf("%s cut%d rows%zu checks%lld selected%lld stopped%lld falls%lld ended%lld\n",name.c_str(),cut,rows.size(),stats.visits,stats.corners,stats.stopped,stats.falls,stats.ended);
    stats.any.show();stats.fast.show();stats.pos.show();stats.slide.show();
    stats.high.show();stats.region.show();stats.road.show();stats.deck.show();
    if constexpr(is_same_v<T,Record>){
        auto &r=rows[stats.deck.index];
        printf("deck index %s %d\n",r.src.c_str(),r.id);
    }else{
        auto &r=rows[stats.deck.index];
        printf("deck index %d %d\n",r.batch,r.id);
    }
    const T &r=rows[stats.deck.index];printf("deck initial t%d",r.t);r.m.print();puts("");
    for(auto s:{stats.low,stats.center,stats.upper}){
        printf("frames %d upper %.9g ",s.states,s.upper);s.peak.show();
        printf("slippery %d upper %.9g ",s.gates,s.allowed);s.gate.show();
        printf("facing %d upper %.9g ",s.downhill,s.admitted);s.possible.show();
        printf("fastest among facing ");s.swift.show();
        if(s.upper>=283.f)printf("needs closer look at %s\n",name.c_str());
    }
    fflush(stdout);
}
int main(){
    init();
    for(int a=0;a<65536;a+=16){
        double x=sn(a),z=cs(a);assert(abs(x*x+z*z-1)<.0001);
    }
    int minx=8192,miny=8192,minz=8192;
    for(int id:choices){
        assert(ts[id].id&&ts[id].y>=.9848077f);
        for(auto p:ts[id].v){minx=min(minx,p.x);miny=min(miny,p.y);minz=min(minz,p.z);}
    }
    printf("lowest vertex x%d y%d z%d\n",minx,miny,minz);
    auto r=readStarts();assert(r.size()==402571);
    screen("to-zero",r,1);
    auto walks0=inputs();
    assert(walks0.size()==1381711);
    screen("walk",walks0,240);
    auto bank=[](string path,int offset,size_t expected){
        auto rows=walks(path,offset);
        assert(rows.size()==expected);
        // All future ground updates shed at least one speed unit.
        // At 270 and below even granting 10.25 from a fresh slide
        // cannot give 283. Include the last slower update as well.
        screen(path,rows,270);
    };
    bank("../west1509/bends",100000,1477490);
    bank("../west1509/seeds",10000,5092515);
    bank("../sweep1184/seeds",0,4679593);
    bank("../sweep1184/east-seeds",0,1668200);
    bank("../sweep1184/tune-seeds",0,955324);
}
