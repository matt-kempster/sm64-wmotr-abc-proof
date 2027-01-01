// Conditional final-flight search over the existing 1033 landing patch.
#define T11_MIDDLE_LIBRARY
#include "t11_middle.cpp"
#include <random>
namespace further {
using namespace middle;
struct Policy {
    int ground=groundDir;
    Turns d=Fit{284,-2272,2048,-2976,8832}.dirs();
    int post=8832,free=32768;
    int firstFive=0,afterEleven=0;
};
// Observe every contact, including the body probes before each air move.
// Add the lengths of all corrections, even when directions cancel.
struct Meter {
    int count=0;
    double total=0;
    double atBounce=0,throughFreefallProbe=0;
    double body=0;
    void touch(int quarter,float radius,int id,float x,float z,float y){
        const auto&t=ts[id];
        float d=t.x*x+t.y*y+t.z*z+t.o;
        total+=hypot(double(t.x*(radius-d)),double(t.z*(radius-d)));
        if(!quarter)body=total;
        ++count;
    }
};
constexpr int early275[]={-1966,-2593,-2225,-106,-3943,-1515,-3127,9115,12102,10476,
    12164,13180,10359,9370,10291,11594,10634,13145,11656,8536,8778,10248,12535,11786,
    13527,10294,11241,9434,6810,7430,8345,7879,9353};
Policy plan275(){
    Policy p;
    p.ground=7440;p.post=6592;p.free=-1152;
    copy(begin(early275),end(early275),p.d.begin()+1);
    return p;
}
constexpr int early271[]={2562,-2689,1871,2758,409,2821,2377,8107,4038,6076,5908,
    7116,5511,6362,7235,8490,7690,9209,8456,10840,10938,10552,13063,11546,11543,
    10566,9385,10906,11402,11894,9721,10375,8857};
Policy plan271(){
    Policy p;
    p.ground=2640;p.post=6944;p.free=-1280;
    copy(begin(early271),end(early271),p.d.begin()+1);
    return p;
}
constexpr int phased271[]={2230,2484,2490,2356,2522,3220,3219,5083,4761,5000,
    5862,5001,6545,6712,6711,6448,9200,7157,9371,9168,9073,9385,11307,11728,
    11562,11991,11138,11171,11563,11140,10252,10348,11265};
Policy phases(int g=2592){
    Policy p;
    p.ground=g;p.post=6112;p.free=256;
    p.firstFive=1328;p.afterEleven=-2112;
    copy(begin(phased271),end(phased271),p.d.begin()+1);
    return p;
}
constexpr int radius271[]={2398,2398,2567,2568,2759,3485,3486,4328,4606,5006,5629,
    5533,6223,6223,6475,6736,7450,7467,8764,8956,10430,10493,11435,11562,11055,
    11078,10847,10767,10492,10975,10457,10488,10567};
Policy radius(){
    Policy p;
    p.ground=2624;p.post=6656;p.free=256;
    p.firstFive=1280;p.afterEleven=-3808;
    copy(begin(radius271),end(radius271),p.d.begin()+1);
    return p;
}
template<class Obs=Quiet>
bool fly(M q,const Policy&p,Run&r,bool project=false,Turns* inputs=nullptr,Obs& obs=nq){
    int changed=0;
    int g=project?nearest(p.ground,stored,landingCamera,changed):p.ground;
    if(inputs)(*inputs)[0]=project?s16(g+stored-landingCamera):g;
    if(!exitAt(q,slide303(q,g,1),r.m))return false;
    for(int i=1;i<=58;i++){
        int offset=i<=r.b+5?p.firstFive:i<=r.b+11?0:p.afterEleven;
        int bin=!r.b?p.d[i]:r.ff?p.free:p.post+offset;
        if(project)bin=nearest(bin,r.m.a,flight::ref[i-1].camera,changed);
        if(inputs)(*inputs)[i]=project?s16(bin+r.m.a-flight::ref[i-1].camera):bin;
        if constexpr(is_same_v<Obs,Meter>)obs.body=obs.total;
        if(!r.step(i,bin,obs)||(i<58&&r.m.z>=5653))return false;
        if constexpr(is_same_v<Obs,Meter>){
            if(i==r.b)obs.atBounce=obs.total;
            if(i==r.ff)obs.throughFreefallProbe=obs.body;
        }
    }
    return r.ff;
}
void verify(float s,const Policy&p,int floor,int quarter,int ff,bool disk=false,int expect=66177){
    M q=middle::cell(s);
    auto v=slide303(q,p.ground,1);
    M launch{};
    assert(exitAt(q,v,launch));
    printf("landing");q.print();printf(" launch");launch.print();
    printf(" velocity %.9f %.9f\n",v.vx,v.vz);
    for(bool project:{false,true}){
        set<Turns> controls;
        set<int> supports;
        int contacts=0;
        double corrections=0,first=0,second=0,third=0;
        Bounds x,y,z;
        int n=0,inner=0;
        float far=0;
        for(int i=-256;i<=256;i++)
        for(int j=-64;j<=64;j++){
            M m=q;
            m.x+=i/16384.f;m.z+=j/2048.f;
            assert(ts[m.f].floor(m.x,m.z)==m.y);
            Run r{};
            Turns d{};
            Meter meter{};
            if(!fly(m,p,r,project,&d,meter)||!hit(r,disk))continue;
            supports.insert(r.atFreefall);
            contacts=max(contacts,meter.count);
            corrections=max(corrections,meter.total);
            first=max(first,meter.atBounce);
            second=max(second,meter.throughFreefallProbe-meter.atBounce);
            third=max(third,meter.total-meter.throughFreefallProbe);
            if(r.b!=33||r.bounce.f!=floor||r.quarter!=quarter||r.ff!=ff)continue;
            assert(hit(r,true));
            inner+=hit(r);
            float dx=r.m.x+6385,dz=r.m.z-5770;
            far=max(far,sqrtf(dx*dx+dz*dz));
            controls.insert(d);
            x.take(r.m.x);y.take(r.m.y);z.take(r.m.z);++n;
        }
        printf("project %d successes %d inner %d max radius %.9f schedules %zu ",project,n,inner,far,controls.size());
        x.show();y.show();z.show();puts("");fflush(stdout);
        assert(n==expect&&controls.size()==1);
        printf("at most %d contacts, %.9f nominal correction, freefall support",contacts,corrections);
        for(int id:supports)printf(" %d",id);
        printf(" segments %.9f %.9f %.9f\n",first,second,third);
        if(project){
            for(int i=0;i<=58;i++){
                auto [a,b]=pad.at((*controls.begin())[i]);
                printf("%s%d(%d,%d)",i?" ":"",i,a,b);
            }
            puts("");
        }
    }
}
float cost(M q,const Policy&p,bool project=false){
    Run r{};
    if(!fly(q,p,r,project)||!r.b)return 1e8;
    float x=abs(r.m.x+6385),y=abs(r.m.y+4397),z=abs(r.m.z-5770);
    if(x<=halfWidth&&z<=halfWidth&&low(r.m.y)&&!hit(r))return 1e8;
    return max(0.f,x-81)+max(0.f,z-81)+8*max(0.f,y-25)+.003f*(x+z+y);
}
bool corners(M q,const Policy&p){
    for(bool project:{false,true}){
        for(int i=-1;i<=1;i++)
        for(int j=-1;j<=1;j++){
            M m=q;
            m.x+=i/64.f;m.z+=j/32.f;
            Run r{};
            if(!fly(m,p,r,project)||!hit(r))return false;
            if(r.b!=33||r.quarter!=4||r.ff!=48)return false;
        }
    }
    return true;
}
mt19937 gen(987);
int pick(int n){return gen()%n;}
void mutate(Policy &p){
    int a=pick(10),v=(1<<pick(8))*16*(pick(5)-2);
    if(a==0)p.ground+=v;
    else if(a==1||a==2)p.post+=v;
    else if(a==3)p.free+=4*v;
    else {
        int k=1+pick(34),last=min(35,k+pick(1<<pick(5)));
        for(int i=k;i<=last;++i)p.d[i]+=v;
    }
}
void show(M q,const Policy&p){
    printf("speed %.9f ground %d post %d %d %d free %d\n",
           q.s,p.ground,p.post+p.firstFive,p.post,p.post+p.afterEleven,p.free);
    for(int i=1;i<=33;++i)printf("%s%d",i==1?"":",",p.d[i]);
    for(bool project:{false,true}){
        Run r{};
        if(fly(q,p,r,project)){
            printf("\nmode %d inner %d disk %d bounce %d q %d ff %d",project,hit(r),hit(r,true),r.b,r.quarter,r.ff);
            r.bounce.print();printf(" end");r.m.print();
        }
    }
    puts("");fflush(stdout);
}
void search(int limit){
    Policy best=plan271();
    M q=middle::cell(284);
    for(int step=1;step<=limit;step++){
        q.s=271.25f-.0625f*step;
        Policy curr=best;
        float score=cost(q,curr);
        for(int trial=0;trial<20000;trial++){
            auto prop=curr;
            for(int k=1+pick(3);k>0;k--)mutate(prop);
            float s=cost(q,prop);
            if(s>score||s==1e8)continue;
            if(s<=.6f&&!corners(q,prop))continue;
            score=s;curr=prop;
            if(s<.6f)break;
        }
        printf("cost %.6f ",score);
        show(q,curr);
        if(score>=.6f||!corners(q,curr))break;
        best=curr;
    }
}
}
#ifndef T11_FURTHER_LIBRARY
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    // Optional heuristic continuation. Its center and corner checks alone
    // cannot certify a region. Run verify() on any proposed schedule.
    if(argc>2)further::search(stoi(argv[2]));
    else {
        further::show(middle::cell(275),further::plan275());
        further::verify(275,further::plan275(),1410,4,48);
        further::show(middle::cell(271.25f),further::plan271());
        further::verify(271.25f,further::plan271(),1417,4,48);
        further::show(middle::cell(271),further::phases());
        further::verify(271,further::phases(),1410,4,48);
        further::show(middle::cell(270.875f),further::radius());
        further::verify(270.875f,further::radius(),1417,4,48,true);
        further::show(middle::cell(271),further::phases(2560));
        further::verify(271,further::phases(2560),1410,4,48,false,35910);
    }
}
#endif
