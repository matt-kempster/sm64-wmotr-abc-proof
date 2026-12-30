// Branch on full-stick steering when continued air control first
// requires a live support within 500. No conventional launch is added.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"
#include "first_slide.h"
struct Route{
    int row,d,split,e,f;
    M before{},land{},leave{};
    int t,q=0,dir=0;
    void show(const char *title){
        printf("%s row%d d%d split%d e%d f%d poll",title,row,d,split,e,f);
        before.print();printf(" t%d",t);land.print();
        if(q){printf(" v%d q%d",dir,q);leave.print();}
        puts("");
    }
};
struct LateBest{
    float v=1e7f; Route witness;
    void add(float a,Route r){if(a<v){v=a;witness=r;}}
};
struct Tally{
    int count=0,fast=0,relaunch=0;
    LateBest speed,yaw,leave;
    void add(Route a){
        count++;
        if(a.land.s<288.390625f)return;
        fast++;
        speed.add(-a.land.s,a);yaw.add(abs(int(s16(a.land.a+14216))),a);
        auto &m=a.land;
        Entry p{};p.x=m.x;p.z=m.z;
        wall(p.x,m.y+60,p.z,50,0,p.prior);wall(p.x,m.y+30,p.z,24,0,p.prior);
        float h;int i=floorAt(p.x,m.y,p.z,h);if(!i)return;
        p.input={p.x,m.y,p.z,m.s,m.a,i};
        bool any=false;
        for(int d:{0,8192,-8192,16384,-16384}){
            Contacts c{};Exit e{};
            if(!roll(p,slide303(p.input,d,1),c,e)||e.end.s<288.390625f)continue;
            a.q=e.q;a.dir=d;a.leave=e.end;
            leave.add(abs(int(s16(a.leave.a+14216))),a);any=true;
        }
        relaunch+=any;
    }
};
int main(int argc,char **argv){
    init();indexCeilings();
    assert(argc==2);ifstream in(argv[1]);string line;assert(getline(in,line));
    map<int,Tally> stats;
    set<tuple<int,int,int,int>> seen;
    int row=0,passed=0,n=0;
    while(getline(in,line)){
        ++row;
        replace(line.begin(),line.end(),',',' ');istringstream s(line);
        int id,age,d0,cut,e0;M b;string field;assert(s>>id);
        for(int j=0;j<7;j++)s>>field;
        assert(s>>age>>b.x>>b.y>>b.z>>b.s>>b.a>>b.f>>d0>>cut>>e0);
        for(int split=cut-4;split<=min(30,cut+4);split++)
        for(int d=d0-3072;d<=d0+3072;d+=128){
            Air prefix{b};prefix.t=prefix.bounce=age;prefix.vy=2*age;
            bool valid=true;
            for(int t=age+1;t<=split;t++)if(prefix.test(d)!=1){valid=false;break;}
            if(!valid)continue;
            for(int e=e0-4096;e<=e0+4096;e+=1024){
                if(!seen.emplace(id,d,split,split==30?0:e).second)continue;
                Air a=prefix;valid=true;
                for(int t=split+1;t<=30;t++)if(a.test(e)!=1){valid=false;break;}
                if(!valid)continue;
                auto [x,y,z,v,ang,h]=a.m;float floor;
                wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);h=floorAt(x,y,z,floor);
                if(!h||y-floor>500)continue;
                passed++;
                for(int f=-32768;f<32768;f+=1024){
                    n++;
                    Air r=a;
                    for(int t=31;t<60;t++){
                        int u=r.test(f);
                        if(u==1)continue;
                        if(u==-3&&live(r.m.f))stats[r.m.f].add({row,d,split,e,f,{x,y,z,v,ang,h},r.m,{},t});
                        break;
                    }
                }
            }
        }
    }
    assert(row==74);printf("to30 %zu poll31 %d branches%d\n",seen.size(),passed,n);
    for(auto &[id,r]:stats){
        printf("floor %d landed %d fast %d relaunch %d\n",id,r.count,r.fast,r.relaunch);
        if(r.fast){
            r.speed.witness.show("highest");
            r.yaw.witness.show("nearest");
            if(r.relaunch)r.leave.witness.show("relaunch");
        }
    }
}
