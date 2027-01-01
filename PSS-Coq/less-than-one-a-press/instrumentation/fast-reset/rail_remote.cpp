// Follow the 1512 departures directly from the projection archive.
// A remote slope is a selected floor, never a missing floor.
#ifndef RAIL_SUPPORT_TILE
#define RAIL_SUPPORT_TILE 16
#endif
#define RAIL_REGIONS_LIBRARY
#include "rail_regions.cpp"
namespace return1512 {
using namespace sweep;
using Cell=pair<int,int>;
using Places=map<Cell,Step>;
struct Range {
    Step p=late::none;
    I x=late::empty,z=late::empty,s=late::empty,gap=late::empty;
    int n=0,ceiling=0;
    void reach(M m,float h,int count){
        ceiling=max(ceiling,edge1033::first(m));
        auto [vx,vz]=edge1033::velocity(m);
        x=hull(x,vx);z=hull(z,vz);s=hull(s,m.s);gap=hull(gap,m.y-h);
        unite(p,{m.x,m.y,m.z});n+=count;
    }
    void show(){
        printf(" ceiling %d count %d gap %.6f %.6f speed %.6f %.6f",ceiling,n,gap.l,gap.h,s.l,s.h);p.show();
        printf(" vx %.6f %.6f vz %.6f %.6f\n",x.l,x.h,z.l,z.h);
    }
};
struct End {
    int n=0;
    Step p=late::none;
    set<int> ids;
    float maxGap=-1e6f;
    void show(int q){
        printf("quarter %d boxes %d maxGap %.6f",q,n,maxGap);p.show();
        printf(" floors");for(int id:ids)printf(" %d",id);puts("");
    }
};
struct Scan {
    // Optional consumer of the gap test, before combining any quarters.
    function<void(int,int,Step,I,I)> onDrop;
    End reached[5];
    int branches=0;
    int lifts[5]={};
    // An ordinary slide copies its horizontal velocity once. Use one
    // velocity box throughout the update, matching the normal of each
    // new support, and only merge after recording the drop test.
    void check(int id,Step initial,I vx,I vz,float width,int cap=0,double minimum=280.80){
        for(float u=vx.l;u<=vx.h;u+=width)
        for(float v=vz.l;v<=vz.h;v+=width){
            I x=I(u,min(vx.h,u+width))*.25f,z=I(v,min(vz.h,v+width))*.25f;
            if(cap){
                // Here ordinary forward speed is the magnitude of the
                // pre-cap vector. Give the rounded speed .01 units of slack.
                auto upper=[](I a){return 4.*max(fabs(a.h),fabs(a.l));};
                auto lower=[](I a){return 4.*max(0.f,max(-a.h,a.l));};
                if(hypot(upper(x),upper(z))<minimum||hypot(lower(x),lower(z))>cap*.001+.01)continue;
            }
            ++branches;
            Places cur;cur.emplace(Cell(id,0),initial);
            for(int q=1;q<=4&&!cur.empty();q++){
                Places next;
                for(auto &[key,p]:cur){
                    float ny=ts[key.first].y;
                    Step s{p.x+slack(x*ny,.002f),p.y,p.z+slack(z*ny,.002f)};
                    wallPass(s,30,24,[&](Step a){wallPass(a,60,50,[&](Step b){
                        auto &e=reached[q];
                        for(int i=int(b.x.l);i<=int(b.x.h);i++)
                        for(int j=int(b.z.l);j<=int(b.z.h);j++){
                            assert(inrange(i,j));
                            float h=0,h2=0;
                            int f=floorAt(i,b.y.l,j,h),f2=floorAt(i,b.y.h,j,h2);
                            auto test=[&](int floor,float y){
                                if(!floor)return;
                                Step c{clip(b.x,span(i)),b.y,clip(b.z,span(j))};
                                if(!valid(c))return;
                                ++e.n;unite(e.p,c);e.ids.insert(floor);e.maxGap=max(e.maxGap,b.y.h-y);
                                if(c.y.h>y+100.f){
                                    ++lifts[q];
                                    if(onDrop){
                                        Step d=c;d.y.l=max(d.y.l,nextafterf(y+100.f,INFINITY));
                                        onDrop(q,floor,d,x,z);
                                    }
                                }
                                if(q==4||c.y.l>y+100.f)return;
                                c.y=y;
                                add(next,Cell(floor,((i+8192)/4)*4096+(j+8192)/4),c);
                            };
                            // At fixed X/Z, as truncated Y increases, the
                            // first eligible floor can only move earlier in
                            // the list. Equal endpoint IDs cover the middle.
                            if(f==f2)test(f,h);
                            else for(int k=int(b.y.l);k<=int(b.y.h);k++){
                                float y=0;int u=floorAt(i,k,j,y);test(u,y);
                            }
                        }
                    });});
                }
                cur.swap(next);
            }
        }
    }
    bool exits()const{return lifts[1]||lifts[2]||lifts[3]||lifts[4];}
    void show(){
        printf("velocity boxes %d possible drop cells %d %d %d %d\n",branches,lifts[1],lifts[2],lifts[3],lifts[4]);
        for(int q=1;q<=4;q++)reached[q].show(q);
        fflush(stdout);
    }
};
// Cover landing heights that can select a given slope after both body polls.
// The same triangle can occur at both distances. The split belongs to the
// height of the feet, not the name of the triangle.
map<int,I> supports[2];
void classify(bool detail=true){
    for(auto &tile:tiles){
        Step s=tile.b;
        // Even +238 on the ground and +166 in the air cannot recover
        // below -2765. The highest launch in the four groups is below -2200.
        if(s.y.h < -2765 || s.y.l > -2000)continue;
        pollBody(s,[&](Step p){ selectFloor(p,[&](Step c,I h,int id,int,Step){
            for(int remote:{0,1}){
                // Both outcomes survive when the intervals straddle the gap.
                I y=c.y;
                if(remote)y.l=max(y.l,nextafterf(h.l+100.f,INFINITY));
                else y.h=min(y.h,h.h+100.f);
                if(y.l>y.h)continue;
                auto it=supports[remote].try_emplace(id,y);
                it.first->second=hull(it.first->second,y);
            }
        });});
    }
    for(int r:{0,1}){
        for(auto &[id,h]:supports[r]){
            auto &f=ts[id];
            int gain=250+ground1033::milli(10.f*sqrtf(f.x*f.x+f.z*f.z));
            if(detail)printf("height %d %d %.9g %.9g %d\n",r,id,h.l,h.h,gain);
        }
        printf("remote %d body supports %zu death %zu %zu\n",r,supports[r].size(),supports[r].count(1652),supports[r].count(1653));
    }
}
void slopes(int id,const Group &g){
    assert(g.area.y.h+166 < -2000);
    printf("launch %d %d %d %d %.9g %.9g\n",id,g.a,g.b,g.u,g.area.y.l,g.area.y.h);
    for(int h:{0,1})for(int r:{0,1}){
        auto goal=h?sweep::tight:sweep::full;
        int turn=goal.turn(g.a,g.b),pairs=0;
        set<int> selected;
        set<pair<int,int>> lengths;
        int top=0,best=0,bestT=0,bestM=0,bestGain=0;
        for(auto &[floor,height]:supports[r]){
            auto &v=ts[floor];
            int gain=250+ground1033::milli(10.f*sqrtf(v.x*v.x+v.z*v.z));
            for(int t=2;t<=30;t++){
                I y=clip(g.area.y+reach[t],height);
                if(y.l>y.h)continue;
                for(int m=2;m<=30;m++){
                    I final=y+I(-301,238)+reach[m];
                    if(!goal.y.meets(final))continue;
                    int bound=g.u+gain+payoff(t+m,turn);
                    if(bound>top){top=bound;best=floor;bestT=t;bestM=m;bestGain=gain;}
                    if(bound<goal.speed)continue;
                    if(!plan(g,t,m,floor,goal,-65536,65535).ok())continue;
                    selected.insert(floor);lengths.emplace(t,m);pairs++;
                }
            }
        }
        if(id==-1)assert(top<goal.speed&&selected.empty());
        printf("best %d %d %d %d %d %d %d %d %d\n",id,h,r,best,bestT,bestM,g.u,bestGain,top);
        printf("group %d target %d remote %d cap %d best %d schedules %zu pairs %d supports %zu",id,h,r,top,best,lengths.size(),pairs,selected.size());
        for(int i:selected)printf(" %d",i);
        puts("");fflush(stdout);
    }
}
void census(const char* archive,const char* path){
    load(archive);
    assert(batches.size()==105);
    auto cwd=filesystem::current_path();filesystem::current_path(path);
    auto starts=readStarts();filesystem::current_path(cwd);
    assert(starts.size()==402571);
    map<Key,int> bank;
    int id=0;
    classify();
    for(auto &[tag,g]:batches){
        if(id==54||id==33||id==35||id==38){
            if(id==54)assert(g.face==1512&&g.a==-12597&&g.b==-12591&&g.u==292936&&g.count==258&&g.members.size()==257);
            else assert(g.face==1509);
            slopes(id,g);
            Range both[2];map<tuple<int,int,int>,Range> bins;
            for(int i:g.members){
                auto &r=rowsIn[i];auto &v=starts.at(r.id);M m=v.m;
                for(int t=v.t+1;t<=r.t;t++){
                    int status=frame(m);assert(status>=0);
                }
                wall(m.x,m.y+60,m.z,50,0);wall(m.x,m.y+30,m.z,24,0);
                float h;m.f=floorAt(m.x,m.y,m.z,h);
                assert(m.f==r.f&&m.a==r.a&&edge1033::first(m)==r.u);
                both[m.y>h+100.f].reach(m,h,r.count);
                bins[{int(m.x)/4,int(m.z)/4,m.y>h+100.f}].reach(m,h,r.count);
                if(id==54)bank[{m.x,m.y,m.z,m.s,m.a,m.f}]=r.count;
            }
            for(int k=0;k<2;k++)if(both[k].n){
                printf("group %d remote %d",id,k);both[k].show();
                if(id!=54){Scan s;s.check(g.face,both[k].p,both[k].x,both[k].z,6);s.show();if(id==38)assert(!s.exits());}
            }
            if(id==33||id==35){
                Scan s;
                int remain=0;
                for(auto &[tag,b]:bins){
                    int before=accumulate(s.lifts,s.lifts+5,0);
                    s.check(g.face,b.p,b.x,b.z,2,b.ceiling);
                    if(accumulate(s.lifts,s.lifts+5,0)!=before)remain+=b.n;
                }
                printf("split group %d bins %zu remain %d\n",id,bins.size(),remain);
                s.show();
            }
        }
        ++id;
    }
    fflush(stdout);
    Range ranges[2][2];int all=0,body=0,prior=0,leave=0,arrive=0;
    int cells[2][7]={};long long frames=0;
    for(auto &r:starts){
        M m=r.m;
        assert(r.m.s<0);
        for(int t=r.t+1;t<=3795&&abs(m.s)>=240;t++){
            if(frame(m)<0)break;
            ++frames;
            if(m.a< -12597||m.a> -12591||m.s<=0)continue;
            ++all;
            M p=m;
            wall(p.x,p.y+60,p.z,50,0);wall(p.x,p.y+30,p.z,24,0);
            float h;p.f=floorAt(p.x,p.y,p.z,h);
            prior+=m.f==1512;
            leave+=m.f==1512&&p.f!=1512;
            arrive+=m.f!=1512&&p.f==1512;
            if(p.f!=1512)continue;
            ++body;
            auto it=bank.find({p.x,p.y,p.z,p.s,p.a,p.f});
            if(it!=bank.end())--it->second;
            ++cells[it!=bank.end()][p.a+12597];
            ranges[it!=bank.end()][p.y>h+100.f].reach(p,h,1);
        }
    }
    assert(frames==27125855&&all==1011&&body==337&&prior==body&&!leave&&!arrive);
    assert(ranges[1][0].n==258&&ranges[0][0].n==79);
    for(int k=0;k<7;k++)printf("yaw %d member %d others %d\n",k-12597,cells[1][k],cells[0][k]);
    printf("all positive at yaw %d on 1512 %d bank %zu\n",all,body,bank.size());
    printf("before body %d leaving %d joining %d\n",prior,leave,arrive);
    for(auto &[k,n]:bank)assert(n==0);
    for(int h=1;h>=0;h--)for(int r=0;r<2;r++){
        auto &b=ranges[h][r];
        if(!b.n)continue;
        printf("member %d remote %d",h,r);b.show();fflush(stdout);
        Scan s;s.check(1512,b.p,b.x,b.z,4);s.show();
        if(h)assert(!s.exits());
        if(!h){
            // The other 79 are within the same yaw band but have
            // different speeds and departure heights. Rebuild both.
            auto g=next(batches.begin(),54)->second;
            g.u=b.ceiling;
            g.area.y=late::empty;
            for(int q=1;q<=4;q++)if(s.lifts[q])g.area.y=hull(g.area.y,s.reached[q].p.y);
            assert(g.area.y.l<=g.area.y.h);
            assert(g.area.y.h<-2200);
            slopes(-1,g);
        }
    }
    assert(optionalLists==0);
    printf("optional wall lists %lld\n",optionalLists);
}
}
#ifndef RAIL_REMOTE_LIBRARY
int main(int argc,char**argv){
    if(argc!=3)return 1;
    link1033::affineContacts=true;
    edge1033::prepare();sweep::setupBands();sweep::envelopes();
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    return1512::census(argv[1],argv[2]);
    assert(link1033::wide==0);
}
#endif
