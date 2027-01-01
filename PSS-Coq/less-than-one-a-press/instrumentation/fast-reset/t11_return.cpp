// Static inverse calculation for the last flight only. Use the recorded
// waiting-star steering as a template. There is no emulator or state editing.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Need assertions, binary32 arithmetic and -ffp-contract=off"
#endif
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
#include "first_slide.h"
namespace flight {
struct Row { M m; int camera; float vy; };
using Turns=array<int,64>;
Turns base{};
Row ref[64];
int landingCamera,stored;
int raw(int v){return v>=8?v-6:v<=-8?v+6:0;}
void read(const char* file) {
    ifstream in(file);
    string s;
    getline(in,s);
    int last=-1;
    while(getline(in,s)){
        stringstream ss(s);
        vector<string> c;
        while(getline(ss,s,','))c.push_back(s);
        if(c[0]!="4410"||c[1]!="descent")break;
        int t=stoi(c[2])-3;
        if(t==-1){landingCamera=stoi(c[14]);stored=stoi(c[15]);}
        if(t<0)continue;
        if(t==57)ref[57].camera=stoi(c[14]);
        if(t>56)break;
        ref[t]={{stof(c[8]),stof(c[9]),stof(c[10]),stof(c[11]),stoi(c[12]),stoi(c[7])},stoi(c[14]),stof(c[13])};
        last=t;
        if(!t)continue;
        float x=raw(stoi(c[4])),y=raw(stoi(c[5])),m=sqrtf(x*x+y*y);
        assert(m>=64);
        x*=64.f/m;y*=64.f/m;
        base[t]=s16(angle(-y,x)+ref[t-1].camera-ref[t-1].m.a);
    }
    assert(last==56&&ref[57].camera==-31541&&stored==-14480);
}
struct Run{
    M m;
    float vy=0;
    int b=0,quarter=0,ff=0;
    M bounce{};
    int atFreefall=0;
    template<class Obs=Quiet> bool step(int i,int d,Obs& obs=nq){
        auto& [x,y,z,s,a,f]=m;
        wall(x,y+60,z,50,0,obs);wall(x,y+30,z,24,0,obs);
        float h;
        f=floorAt(x,y,z,h);
        if(!f||(y<=h&&!(b&&i==b+1))||y+160>=ceiling(x,z,h))return false;
        if(!ff&&i>30&&y-h>500){ff=i;atFreefall=f;}
        s-=.35f;s+=1.5f*cs(d);s-=1.f;
        if(!ff)a=s16(int(a+512.f*sn(d)));
        float side=ff?10*sn(d):0;
        float dx=.25f*(s*sn(a)+side*sn(a+16384));
        float dz=.25f*(s*cs(a)+side*cs(a+16384));
        for(int q=1;q<=4;q++){
            x+=dx;z+=dz;y+=.25f*vy;
            int u=wall(x,y+150,z,50,q,obs),l=wall(x,y+30,z,50,q,obs);
            f=floorAt(x,y,z,h);
            if(!f||max(y,h)+160>=ceiling(x,z,h))return false;
            if(y<=h){
                if(ff||b||vy>=0||ts[f].y<.98480773f)return false;
                y=h;vy=-.5f*max(-75.f,vy-4);
                b=i;quarter=q;bounce=m;
                return true;
            }
            int w=u?u:l;
            if(w&&abs(int(s16(ts[w].ang-a)))>24576)return false;
        }
        vy=max(-75.f,vy-4);
        return true;
    }
};
void regression(){
    Run r{ref[0].m};
    for(int i=1;i<=56;i++){
        M m=ref[i].m;
        if(!r.step(i,base[i])||m.x!=r.m.x||m.y!=r.m.y||m.z!=r.m.z||m.s!=r.m.s||m.a!=r.m.a||m.f!=r.m.f||r.vy!=ref[i].vy){
            printf("mismatch %d d %d",i,base[i]);r.m.print();printf(" vs");m.print();puts("");exit(1);
        }
    }
    assert(r.b==35&&r.quarter==1&&r.ff==49);
    printf("archive 4410 descent, matched 56 movements; rebound %d.%d freefall %d\n",r.b,r.quarter,r.ff);
}

constexpr float halfWidth=169434.f/2048;
struct Plan { int zb,early,brake; float incoming; int bend,drop; };
struct Link { M land; M depart; Turns dirs; };
bool exitAt(M m,Motion v,M& departure){
    Entry e{};e.input=m;e.x=m.x;e.z=m.z;
    float h0;
    if(wall(e.x,m.y+60,e.z,50,0)||wall(e.x,m.y+30,e.z,24,0)||
       floorAt(e.x,m.y,e.z,h0)!=m.f||h0!=m.y||m.y+160>=ceiling(e.x,e.z,h0))return false;
    Contacts c{};Exit r;
    if(!roll(e,v,c,r)||r.q!=4||c.size||r.end.f!=1653)return false;
    departure=r.end;
    return true;
}
constexpr int groundDir=2816;
bool link(const Plan& p,Link& l) {
    // Invert the final air leg at the 1585 column. Start with a slope law,
    // not an independent choice of departure position or launch speed.
    auto &d=l.dirs;
    d=base;
    d[1]+=p.early;
    d[2]+=p.early;
    for(int i=19;i<=27;i++)d[i]+=p.bend;
    for(int i=36-p.brake;i<=35;i++)d[i]=s16(32768-(d[i]&~15));
    M& m=l.land;
    m.s=p.incoming;m.f=1033;m.a=-13863;
    auto v=slide303(m,groundDir,1);
    if(v.s>299.925||v.yaw!=angle(v.vz,v.vx)||v.yaw!=-13810)return false;
    float s=v.s;
    int a=v.yaw;
    double dz=0;
    for(int i=1;i<=35;i++){
        s-=.35f;s+=1.5f*cs(d[i]);s-=1.f;
        a=s16(int(a+512.f*sn(d[i])));
        dz+=(i==35?.25:1.)*(s*cs(a));
    }
    auto &lip=ts[1028];
    // Obtain landing Z from rebound Z. At movement 35 quarter 1 the
    // drop is 1827.75, versus 1809 through the previous movement.
    float z3=p.zb+(p.zb<0?-.5:.5)-dz-lip.y*v.vz*.25;
    if(z3<-5820||z3>-5701)return false;
    float h=ts[1585].floor(0,p.zb);
    float x3=floorf((-(h+p.drop)*lip.y-int(z3)*lip.z-lip.o)/lip.x)+.5f;
    if(!lip.contains(x3,z3))return false;
    double factor=.25*(ts[1033].y+2.*ts[1029].y);
    m.x=x3-factor*v.vx;m.z=z3-factor*v.vz;m.y=ts[m.f].floor(m.x,m.z);
    if(!ts[m.f].contains(m.x,m.z))return false;
    return exitAt(m,v,l.depart)&&abs(l.depart.x-x3-lip.y*v.vx*.25f)<=.002f&&
       abs(l.depart.z-z3-lip.y*v.vz*.25f)<=.002f&&l.depart.y==lip.floor(x3,z3);
}
bool low(float y){return y>=-4424&&y< -4370;}
bool hit(Run r,bool disk=false){
    auto [x,y,z,s,a,f]=r.m;
    float dx=x+6385,dz=z-5770;
    if(!r.ff||!low(y))return false;
    if(disk?sqrtf(dx*dx+dz*dz)>=117:abs(dx)>halfWidth||abs(dz)>halfWidth)return false;
    // Same early interaction clock as box_star.cpp. Account for
    // the underside of the box while its collision is still loaded.
    int first=0;
    for(int i=0;i<=15;i++){
        if(!first&&y>=-4370&&y<=-4150)first=i;
        if((!first||i<=first+2)&&y+160>=-4140)return false;
        float h,u=x,v=z;
        if(wall(u,y+60,v,50,0)||wall(u,y+30,v,24,0)||
          !floorAt(x,y,z,h)||y<=h||y+160>=ceiling(x,z,h))return false;
        if(i<10)y+=20-2*i;
    }
    return first&&first+12<=15&&y>=-4325&&y<=-4115;
}
struct Result {
    Plan plan{};
    Link link{};
    int turn=0,ff=0;
    float error=10000;
    float minS=999;
};
struct Range { int first,last,step; };
struct Grid {
    Range reboundZ,tenths,drop,bend,early;
    int maxBrake;
};
// Refine around the low-speed end of the preceding scan. Overlap is
// deliberate. Never interpret the counts as distinct controller histories.
constexpr Grid grids[]={
    {{198,270,8}, {2800,2990,4},{1825,1825,1},{1024,9216,1024},{-3504,2400,64},10},
    {{198,270,16},{2850,2950,4},{1811,1823,3},{1024,9216,1024},{-3504,2400,64},3},
    {{198,217,3}, {2900,2945,1},{1811,1823,2},{4096,7680,512}, {-1600,0,32},1}
};
void find(int pass,Result& best){
    auto [z,s,drop,k,e,braking]=grids[pass];
    int count[5]={};
    constexpr int n=23;
    for(int zb=z.first;zb<=z.last;zb+=z.step){
        float y=ts[1585].floor(0,zb);
        if(!low(y+39.5f*n-2*n*n))continue;
        for(int si=s.first;si<=s.last;si+=s.step)
        for(int b=0;b<=braking;b++)
        for(int ap=drop.first;ap<=drop.last;ap+=drop.step)
        for(int bend=k.first;bend<=k.last;bend+=k.step)
        for(int early=e.first;early<=e.last;early+=e.step){
            Link l{};
            Plan p{zb,early,b,si/10.f,bend,ap};
            if(!link(p,l))continue;
            ++count[0];
            Run r{l.depart};
            bool ok=true;
            for(int i=1;i<=35&&ok;i++)ok=r.step(i,l.dirs[i]);
            if(!ok||r.b!=35||r.quarter!=1||r.m.f!=1585||int(r.m.z)!=zb)continue;
            ++count[1];
            for(int d=23040;d<=32256;d+=256){
                Run a=r;ok=true;
                for(int i=36;i<=35+n&&ok;i++)ok=a.step(i,a.ff?32768:d);
                if(!ok)continue;
                ++count[2];
                if(!a.ff)continue;
                ++count[3];
                auto m=a.m;
                float err=max(abs(m.x+6385),abs(m.z-5770));
                if(!hit(a))continue;
                ++count[4];
                if(tie(l.depart.s,err)<tie(best.minS,best.error))best={p,l,d,a.ff,err,l.depart.s};
            }
        }
    }
    printf("grid %d exits %d rebounds %d ends %d freefall %d hits %d\n",
           pass,count[0],count[1],count[2],count[3],count[4]);
}

// A frozen-camera comparison only. Never use the reference positions or
// velocities as substitutes for the computed path. In a different history
// the camera and the stored slide angle at the landing can both differ.
map<int,pair<int,int>> pad;
void sticks(){
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        float x=raw(i),y=raw(j),m=sqrtf(x*x+y*y);
        if(m<64)continue;
        x*=64.f/m;y*=64.f/m;
        int a=angle(-y,x);
        for(int offset:{-65536,0,65536})pad.emplace(a+offset,pair{i,j});
    }
}
int nearest(int dir,int facing,int camera,int& changed){
    int center=s16((dir&~15)+8+facing-camera);
    auto it=pad.lower_bound(center);
    if(center-prev(it)->first<=it->first-center)--it;
    int d=s16(it->first+camera-facing);
    if((uint16_t(d)>>4)!=(uint16_t(dir)>>4))++changed;
    return d;
}
struct Bounds{
    float lo=1.e6,hi=-1.e6;
    void take(float v){lo=min(lo,v);hi=max(hi,v);}
    void show(){printf("[%.9g,%.9g]",lo,hi);}
};
void verify(const Result& r,bool round){
    M m=r.link.land;
    int changed=0;
    int ground=round?nearest(groundDir,stored,landingCamera,changed):groundDir;
    auto v=slide303(m,ground,1);
    assert(v.s==r.minS&&angle(v.vz,v.vx)==v.yaw&&v.yaw==-13810);
    Bounds x,z,y;
    int good=0;
    for(int i=-256;i<=256;i++)
    for(int j=-64;j<=64;j++){
        M q=m;
        q.x+=i/16384.f;q.z+=j/2048.f;
        assert(ts[1033].floor(q.x,q.z)==m.y);
        Run a{};
        if(!exitAt(q,v,a.m))continue;
        bool center=!i&&!j,ok=true;
        if(center){
            printf("%s exit",round?"camera projection":"relative bins");
            a.m.print();puts("");
        }
        int diff=changed;
        for(int k=1;k<=58;k++){
            // The stick is still turning during the timer switch.
            int d=k<=35?r.link.dirs[k]:(k<=r.ff?r.turn:32768);
            if(round)d=nearest(d,a.m.a,ref[k-1].camera,diff);
            if(!a.step(k,d)){ok=false;break;}
            // Leave the box alone until the final low approach.
            if(k<58&&a.m.z>=5653){ok=false;break;}
            if(center&&(k==35||a.ff==k||k==58)){
                printf("air %d",k);a.m.print();
                printf(" vy %.6f changes %d\n",a.vy,diff);
            }
        }
        if(!ok||a.b!=35||a.quarter!=1||a.bounce.f!=1585||a.ff!=r.ff||!hit(a))continue;
        x.take(a.m.x);y.take(a.m.y);z.take(a.m.z);++good;
    }
    printf("%d of %d positions",good,513*129);
    if(good){printf(" end ");x.show();y.show();z.show();}
    puts("");
    assert(good==513*129);
}
}
#ifndef T11_RETURN_LIBRARY
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();
    flight::Result r;
    for(int pass:{0,1,2})flight::find(pass,r);
    assert(r.minS==295.248077392578125f&&r.link.land.s==294.3f&&r.ff==51);
    auto p=r.plan;
    printf("Z %d early %d brake %d drop %d bend %d turn %d ff %d land",
           p.zb,p.early,p.brake,p.drop,p.bend,r.turn,r.ff);
    r.link.land.print();printf(" exit");r.link.depart.print();puts("");
    flight::sticks();
    flight::verify(r,false);
    flight::verify(r,true);
}
#endif
