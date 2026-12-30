// Deliberately supply an already-active butt slide over the death plane.
// Verify exact binary32 joins to the saved rebound states; this bypasses
// the action-entry check, which depends on how the slide was obtained.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Requires checked assertions and ordinary binary32."
#endif
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
namespace remote {
struct Goal {int t,j,n;M m;int k,d,e;float Y;};
bool same(M a,M b){
    return tie(a.f,a.x,a.y,a.z,a.s,a.a)==tie(b.f,b.x,b.y,b.z,b.s,b.a);
}
struct Plan {M start,end;int ground,air,q;float h;};
bool seek(const Goal &g, int a, int q,Plan &sol){
    M m=g.m;
    for(int j=g.j;j>=1;--j){
        for(int u=0;u<(j==g.j?q:4);u++){
            m.x-=m.s*sn(m.a)*.25f;
            m.z-=m.s*cs(m.a)*.25f;
            m.y+=j-1;
        }
        m.s=m.s+1.f-1.5f*cs(a)+.35f;
        float turn=512.f*sn(a);
        int b=s16(m.a-int(turn));
        if(s16(int(b+turn))!=m.a)b=s16(b-1);
        if(s16(int(b+turn))!=m.a)b=s16(b+2);
        if(s16(int(b+turn))!=m.a)return false;
        m.a=b;
    }
    // Try a death-plane takeoff with the first eligible quarter
    // meeting the designated upper-road surface in the next j movements.
    float y0=m.y,h;
    bool fly=false;
    for(float y=ceilf(y0-78.f)-.5f;y<=y0;y+=1.f){
        m.y=y;
        m.f=floorAt(m.x,y,m.z,h);
        if(m.f!=1652||y<=h+100.f)continue;
        Air test{m};int r=0;
        for(int j=1;j<=g.j;j++){r=test.test(a);if(r!=1)break;}
        if(r==2&&test.bounce==g.j&&same(test.m,g.m)){fly=true;break;}
    }
    if(!fly)return false;
    // Ground directions relative to slide yaw. A nearly sideways
    // full stick can leave facing 512 units from the initial heading.
    for(int d:{16384,-16384,0,15872,-15872,16896,-16896,17408,-17408}){
        Entry e{};e.input=m;
        e.input.a=s16(m.a-(d>0?512:d<0?-512:0));
        e.input.s=m.s/(.98f+.02f*cs(d));
        for(int i=0;i<6;i++){
            Motion mv=slide303(e.input,d,1.f);
            if(mv.yaw!=m.a)break;
            if(mv.s!=m.s){e.input.s+=m.s-mv.s;continue;}
            e.x=e.input.x=m.x-mv.vx*.25f;e.z=e.input.z=m.z-mv.vz*.25f;
            float x=e.x,z=e.z;
            if(wall(x,m.y+60,z,50,0)||wall(x,m.y+30,z,24,0))break;
            if(floorAt(x,m.y,z,h)!=1652||m.y+160>=ceiling(x,z,h))break;
            Contacts hits;Exit out;
            if(!roll(e,mv,hits,out)||out.q!=1||!same(out.end,m))break;
            sol={e.input,m,d,a,q,h};
            return true;
        }
    }
    return false;
}
bool attempt(Goal g,Plan& p){
    for(int a:{0,16384,-16384,32768,8192,-8192,24576,-24576,12288,-12288})
    for(int q=1;q<=4;q++)
        if(seek(g,a,q,p))return true;
    return false;
}
void show(const Goal &g,const Plan &p){
    printf("target %d j%d n%d first ",g.t,g.j,g.n);p.start.print();
    printf(" d%d launch",p.ground);p.end.print();
    printf(" d%d q%d contact",p.air,p.q);g.m.print();
    printf(" split%d %d %d\n",g.k,g.d,g.e);
    if(g.m.f==1599){
        auto mv=slide303(p.start,p.ground,1.f);
        auto bits=[](float f){uint32_t b;memcpy(&b,&f,4);return b;};
        printf("roll vx %.9g vz %.9g bits %u %u\n",mv.vx,mv.vz,bits(mv.vx),bits(mv.vz));
        for(auto point:{p.start,p.end,g.m}){
            int x=point.x,z=point.z;
            printf("floors %d %d",x,z);
            for(auto&t:ts)if(t.id&&t.y>.01f&&t.contains(x,z)){
                float h=t.floor(x,z);
                printf(" id %d h %.9g bits %u margin %.9g",t.id,h,bits(h),int(p.start.y)-(h-78.f));
            }
            puts("");
        }
    }
}
void band(const Goal& g,const Plan& p){
    assert(g.m.f==1599&&p.ground==15872&&p.air==0);
    int count=0;
    for(float y=nextafterf(-377.f,INFINITY);y<=-352.f;y=nextafterf(y,INFINITY)){
        Entry e{};e.input=p.start;e.input.y=y;
        e.x=p.start.x;e.z=p.start.z;
        float h;
        assert(!wall(e.x,y+60,e.z,50,0)&&!wall(e.x,y+30,e.z,24,0));
        assert(floorAt(e.x,y,e.z,h)==1652&&y+160.f<ceiling(e.x,e.z,h));
        Motion mv=slide303(e.input,p.ground,1.f);
        Contacts hits;Exit out;
        M expected=p.end;expected.y=y;
        assert(roll(e,mv,hits,out)&&out.q==1&&same(out.end,expected));
        Air air{out.end};
        assert(air.test(p.air)==2&&air.vy==2&&same(air.m,g.m));
        count++;
    }
    assert(count==819200);
    printf("exact 1599 joins across %d binary32 heights in (-377, -352]\n",count);
}
}
int main(int argc,char **argv){
    setup();indexCeilings();assert(argc==2);
    ifstream src(argv[1]);assert(src);string s;
    map<tuple<int,int,int>,int> n,yes;
    set<tuple<int,int,float,float,float,int>> hits;
    int joins=0,support=0,live=0,prior=0;bool saved=false;
    while(getline(src,s)){
        remote::Goal g;
        if(s.rfind("target,",0)==0)saved=true;
        replace(s.begin(),s.end(),',',' ');
        if(s.rfind("result ",0)==0)s=s.substr(7);
        auto &m=g.m;
        if(sscanf(s.c_str(),"%d %d %d %d %f %f %f %f %d %d %d %d %f",
            &g.t,&g.j,&g.n,&m.f,&m.x,&m.y,&m.z,&m.s,&m.a,&g.k,&g.d,&g.e,&g.Y)!=13)continue;
        auto key=make_tuple(m.f,g.j,g.n);n[key]++;
        remote::Plan p;
        if(remote::attempt(g,p)){
            if(!yes[key]++)remote::show(g,p);
            if(saved)remote::band(g,p);
            joins++;hits.emplace(m.f,g.j,m.x,m.z,m.s,m.a);
            // At the supplied start, could the previous quarter have
            // reached these feet via the ordinary snap to a static floor?
            bool on=false,accepted=false;
            int x=p.start.x,z=p.start.z;
            for(auto&t:ts)if(t.id&&t.y>.01f&&t.contains(x,z)){
                float h=t.floor(x,z);
                if(h==p.start.y)on=true;
                if(t.id!=1652&&t.id!=1653&&int(p.start.y)>=h-78.f)accepted=true;
            }
            support+=on;live+=accepted;
            // A spent-bounce landing can leave butt slide active. Grant
            // both intervening body pushes and one unit of Y slack.
            Step from{p.start.x,{p.start.y-1,p.start.y+1},p.start.z};
            pre(from,30,24);pre(from,60,50);
            prior+=!supports(from,false).empty();
        }
    }
    int total=0;
    for(auto &[k,count]:n){
        auto [id,j,moves]=k;total+=count;
        printf("group %d j%d n%d %d / %d\n",id,j,moves,yes[k],count);
    }
    printf("schedules %d distinct rebounds %zu support %d eligible live %d\n",joins,hits.size(),support,live);
    assert(!support&&!live);
    printf("possible prior support before body pushes %d\n",prior);
    assert((total==4414&&joins==726&&hits.size()==726)||(total==3&&joins==1));
}
