// Delayed second contact on 1541 after a supplied first rebound.
// The earlier launch lower bounds come from lift41. Here the continuation
// has no prescribed landing time, stick schedule or prior support.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main lift41_original
#include "lift41.cpp"
#undef main
#pragma GCC diagnostic pop

namespace late {
using lift::Goal;
using lift::gravity;
const I empty(1e6,-1e6);
struct Arrival {I x,z,speed;int low,high;};
const Arrival aimed{{1493,1495},{-2787,-2785},291.265625f,-23216,-23216};
const Arrival broad{{1489,1512},{-2788,-2765},{288.390625f,292},-23632,-23201};
const Step none{empty,empty,empty};

void unite(Step &all,Step p){
    all.x=hull(all.x,p.x);all.y=hull(all.y,p.y);all.z=hull(all.z,p.z);
}
void print(Step p){
    for(auto r:{p.x,p.y,p.z})printf(",%.9g,%.9g",r.l,r.h);
}
// Both lift41 tables report downward speed as a positive magnitude. Restore
// the negative sign before gravity and the game’s negation and halving.
I liftFor(int age,I magnitude){
    return {-lift::after(-magnitude.l,age)*.5f,-lift::after(-magnitude.h,age)*.5f};
}
I height(int floor,I X,I Z){
    I y=empty;
    for(int x=int(X.l);x<=int(X.h);x++)for(int z=int(Z.l);z<=int(Z.h);z++)
        if(ts[floor].contains(x,z))y=hull(y,ts[floor].floor(x,z));
    assert(y.l<=y.h);
    return y;
}
I component(Arrival a,int prev,bool xaxis){
    I s=a.speed+I(-.16f*prev,2.86f*prev);
    I v=empty;
    for(int d=(a.low-513*prev)&~15;d<=a.high+513*prev;d+=16){
        v=hull(v,s*(xaxis?sn(d):cs(d)));
    }
    return v*.25f+I(-.002f,.002f);
}
// Return the earlier location or the preceding poll if this is quarter
// one. A frame-start poll is AFTER the two frame wall passes.
void quarter(Step &p,I dx,I dz){
    pre(p,30,50);pre(p,150,50);
    p.x=p.x-dx;p.z=p.z-dz;
    p.y=p.y+I(18.747f,18.753f);
}
void unpoll(Step &p){pre(p,30,24);pre(p,60,50);}

// The floor test alone permits a crossing nearly 79 units below the
// road. To sharpen this, try the low part in one-unit slices. The
// preceding quarter must still be airborne. If this is quarter 1, the
// preceding accepted position is before the start-of-frame wall polls.
// Check the selected surface at both vertical endpoints in each X/Z
// cell. A floor can enter the ordered list as Y rises but cannot leave.
void preceding(I dx,I dz){
    Step total=none;
    I floors=empty;
    for(int y=-2024;y< -1958;y++){
        Step p{broad.x,I(y,y+1),broad.z};
        quarter(p,dx,dz);
        for(bool first:{false,true}){
            if(first)unpoll(p);
            unite(total,p);
            assert(p.y.h< -1939);
            for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
                float hl,hh;
                int a=floorAt(x,p.y.l,z,hl),b=floorAt(x,p.y.h,z,hh);
                assert((a==1220||a==1541)&&a==b&&hl==hh&&hl>=-1939);
                floors=hull(floors,hl);
            }
        }
    }
    printf("low crossing predecessor");total.show();
    printf(" floor [%.9g,%.9g]\n",floors.l,floors.h);
}
// A poll can stay in airborne butt slide after update 30 only if
// the selected floor is no more than 500 below Mario at that poll.
void timed(Step p){
    assert(p.x.l>=2277&&p.x.h<=3500&&p.z.l>=-2808&&p.z.h<=-970&&
           p.y.l>=-7600&&p.y.h<=-1510);
    // No order assumption. Even an arbitrary triangle covering this
    // integer X/Z and within query range would be insufficient.
    set<int> ids;
    float lowGap=INFINITY;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
        bool any=false;
        for(auto t:grid[box(x,z)].f){
            if(!t->contains(x,z))continue;
            float h=t->floor(x,z);
            if(int(p.y.h)<h-78.f)continue;
            any=true;ids.insert(t->id);
            lowGap=min(lowGap,p.y.l-h);
        }
        assert(any);
    }
    assert(lowGap>500.f);
    printf(",%.9g,",lowGap);
    assert(ids.size()==1&&ids.count(1652));
    printf("%d",*ids.begin());
    puts("");
}
void timers(Arrival a,const char* label){
    I h=height(1541,a.x,a.z);assert(h.l>=-1944&&h.h<=-1940);
    for(int q=1;q<=4;q++){
        Step p{a.x,{-1958,-1939},a.z};
        for(int k=0;k<=4;k++){
            auto dx=component(a,k,true),dz=component(a,k,false);
            for(int j=0;j<(k?4:q);j++)quarter(p,dx,dz);
            if(k<4)unpoll(p);
        }
        printf("%s,%d",label,q);print(p);timed(p);
    }
}

vector<Goal> centers(const string& dir,const char *logpath){
    vector<Goal> rows;
    ifstream in(dir+"/spent1541-1606.csv");assert(in);string line;
    getline(in,line);
    while(getline(in,line)){
        Goal g;
        assert(sscanf(line.c_str(),"%d,%d,%f,%f,%f,%f,%d",
                      &g.f,&g.age,&g.x,&g.y,&g.z,&g.s,&g.a)==7);
        rows.push_back(g);
    }
    assert(rows.size()==18);
    const Goal jp{1601,2,4573.7958984375f,-403.5018310546875f,5935.4306640625f,305.363311767578125f,32573};
    rows.push_back(jp);
    ifstream log(logpath);assert(log);int group=0;
    while(getline(log,line)){
        if(line.rfind("trials ",0)==0){group++;continue;}
        Goal g;
        if(group!=1||sscanf(line.c_str(),"contact %d %d %f %f %f %d",&g.f,&g.age,&g.x,&g.z,&g.s,&g.a)!=6||g.f!=1601)continue;
        if(g.x==jp.x&&g.z==jp.z&&g.s==jp.s&&g.a==jp.a&&g.age==jp.age)continue;
        g.y=ts[g.f].floor(g.x,g.z);
        rows.push_back(g);
    }
    assert(rows.size()==41);
    return rows;
}
struct Window {
    int lo=10000,hi=0,n=0;
    // Clock in quarters, including the spent bounce update even when
    // contact occurred before its final quarter.
    void add(int t){
        if(n)assert(t==hi+1);
        lo=min(lo,t);hi=max(hi,t);n++;
    }
};
Window times(Goal g,I contact,I initial){
    Window window;
    I y=height(g.f,{g.x-1,g.x+1},{g.z-1,g.z+1}),v=initial;
    assert(y.l>=-532&&initial.l>=19&&initial.h<=37.5f);
    // Bound binary32 Y by direct evaluation at each endpoint.
    // Ordinary gravity and addition both preserve order.
    for(int j=1;j<=60;j++){
        for(int q=1;q<=4;q++){
            y=y+v*.25f;
            if(y.meets(contact)){
                assert(g.age+j>=37&&j>=34);
                assert(v.l==-75&&v.h==-75);
                window.add(4*(g.age+j-1)+q);
            }
        }
        v={gravity(v.l),gravity(v.h)};
        if(j==29)assert(v.l==-75&&v.h==-75);
    }
    assert(y.h<contact.l&&v.h==-75);
    assert(window.n>0);
    return window;
}
void emit(const string& dir,const char *logpath,const char *table){
    auto rows=centers(dir,logpath);
    ifstream in(table);string line;assert(in&&getline(in,line));
    vector<lift::Timing> plans=lift::readSchedule(dir.c_str(),rows);
    int i=0,n=0;set<int> ids;
    puts("id,floor,age,first_q,down_min,up_min,up_max,planned_update,planned_q,earliest_update,earliest_q,latest_update,latest_q,quarters,fifth_poll_min,timer_survivors");
    while(getline(in,line)){
        string lineField;
        vector<string> fields;istringstream data(line);
        while(getline(data,lineField,','))fields.push_back(lineField);
        int id=stoi(fields.at(0)),q=stoi(fields.at(3));auto g=rows.at(id-1);
        assert(i++==4*(id-1)+q-1&&g.age==stoi(fields[2])&&g.f==stoi(fields[1]));
        if(fields[23].empty())continue;
        auto plan=plans.at(id-1);
        assert(plan.n==stoi(fields[24])&&plan.q==stoi(fields[25]));
        float d=stof(fields[23]);assert(d>=30&&d<=75&&g.age>=2&&g.age<=3);
        auto vy=liftFor(g.age,{d,75});
        // First establish terminal motion BEFORE using the prior-quarter
        // check to narrow the unsnapped landing interval.
        Window wide=times(g,{-2024,-1940},vy);
        Window t=times(g,{-1958,-1940},vy);
        assert(wide.lo==t.lo&&wide.hi>=t.hi);
        int first=(t.lo+3)/4,last=(t.hi+3)/4;
        assert(first-4>30);
        printf("%d,%d,%d,%d,%.9g,%.9g,%.9g,%d,%d,%d,%d,%d,%d,%d,%d,0\n",
               id,g.f,g.age,q,d,vy.l,vy.h,g.age+plan.n+1,plan.q,first,(t.lo-1)%4+1,last,(t.hi-1)%4+1,t.n,first-4);
        n++;ids.insert(id);
    }
    assert(i==164&&n==86&&ids.size()==25);
}
}
#ifndef PSS_LATE1541_LIBRARY
int main(int argc,char**argv){
    assert(argc==4);setup();
    late::preceding(late::component(late::broad,0,true),late::component(late::broad,0,false));
    puts("target,contact_q,xlo,xhi,ylo,yhi,zlo,zhi,gap_lower,eligible_floors");
    late::timers(late::aimed,"aimed");
    late::timers(late::broad,"broad");
    late::emit(argv[1],argv[2],argv[3]);
}

#endif
