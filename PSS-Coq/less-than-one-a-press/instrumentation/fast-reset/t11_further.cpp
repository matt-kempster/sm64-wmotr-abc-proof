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
bool fly(M q,const Policy&p,Run&r,bool project=false,Turns* inputs=nullptr){
    int changed=0;
    int g=project?nearest(p.ground,stored,landingCamera,changed):p.ground;
    if(inputs)(*inputs)[0]=project?s16(g+stored-landingCamera):g;
    if(!exitAt(q,slide303(q,g,1),r.m))return false;
    for(int i=1;i<=58;i++){
        int bin=!r.b?p.d[i]:r.ff?p.free:p.post;
        if(project)bin=nearest(bin,r.m.a,flight::ref[i-1].camera,changed);
        if(inputs)(*inputs)[i]=project?s16(bin+r.m.a-flight::ref[i-1].camera):bin;
        if(!r.step(i,bin)||(i<58&&r.m.z>=5653))return false;
    }
    return r.ff;
}
void verify(float s,const Policy&p,int floor,int quarter,int ff){
    M q=middle::cell(s);
    auto v=slide303(q,p.ground,1);
    M launch{};
    assert(exitAt(q,v,launch));
    printf("landing");q.print();printf(" launch");launch.print();
    printf(" velocity %.9f %.9f\n",v.vx,v.vz);
    for(bool project:{false,true}){
        set<Turns> controls;
        Bounds x,y,z;
        int n=0;
        for(int i=-256;i<=256;i++)
        for(int j=-64;j<=64;j++){
            M m=q;
            m.x+=i/16384.f;m.z+=j/2048.f;
            assert(ts[m.f].floor(m.x,m.z)==m.y);
            Run r{};
            Turns d{};
            if(!fly(m,p,r,project,&d)||!hit(r))continue;
            if(r.b!=33||r.bounce.f!=floor||r.quarter!=quarter||r.ff!=ff)continue;
            controls.insert(d);
            x.take(r.m.x);y.take(r.m.y);z.take(r.m.z);++n;
        }
        printf("project %d successes %d schedules %zu ",project,n,controls.size());
        x.show();y.show();z.show();puts("");fflush(stdout);
        assert(n==66177&&controls.size()==1);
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
    printf("speed %.9f ground %d post %d free %d\n",q.s,p.ground,p.post,p.free);
    for(int i=1;i<=33;++i)printf("%s%d",i==1?"":",",p.d[i]);
    for(bool project:{false,true}){
        Run r{};
        if(fly(q,p,r,project)){
            printf("\nmode %d hit %d bounce %d q %d ff %d",project,hit(r),r.b,r.quarter,r.ff);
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
    }
}
