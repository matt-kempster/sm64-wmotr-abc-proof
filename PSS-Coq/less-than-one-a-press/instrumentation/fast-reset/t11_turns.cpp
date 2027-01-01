// Full direction tests for the last ordinary airborne slide on 1033.
#define T11_FIXED271_LIBRARY
#include "t11_fixed271.cpp"
namespace turn {
using namespace further;
void trace(float s,Policy p){
    M m=middle::cell(s); Run r; Meter o;
    if(!exitAt(m,slide303(m,p.ground,1),r.m)){puts("no takeoff");return;}
    for(int i=1;i<=58;i++){
        int offset=i<=r.b+5?p.firstFive:i<=r.b+11?0:p.afterEleven;
        int bin=!r.b?p.d[i]:r.ff?p.free:p.post+offset;
        if(!r.step(i,bin,o)){printf("stop %d\n",i);break;}
        printf("%d ",i);r.m.print();printf(" %d %d %.6f\n",r.b,r.ff,o.total);
    }
}
double error(const Run&r){
    double dx=r.m.x+6385,dz=r.m.z-5770;
    double miss=max(0.,fabs(r.m.y+4397.)-26.8);
    return hypot(dx,dz)+20*miss;
}
bool corners(float s,const Policy&p){
    auto m=middle::cell(s);
    for(int i:{0,-1,1})for(int j:{0,-1,1})for(bool pr:{false,true}){
        Run r{};
        auto q=m;q.x+=i/64.f;q.z+=j/32.f;
        if(!fly(q,p,r,pr)||!hit(r,true)||r.b!=33||r.quarter!=4||r.ff!=48)return false;
    }
    return true;
}
double cost(M q,const Policy&p){
    Run r{};
    if(!fly(q,p,r)||r.b!=33||r.quarter!=4||r.ff!=48)return 1e9;
    return error(r);
}
void change(Policy&p){
    int k=pick(10),u=(pick(7)-3)*(16<<pick(7));
    if(k==0)p.post+=u;
    else if(k==1)p.free+=u;
    else if(k==2)p.firstFive+=u;
    else if(k==3)p.afterEleven+=u;
    else {
        int a=1+pick(33),b=min(33,a+pick(1<<pick(5)));
        for(int j=a;j<=b;j++)p.d[j]+=u;
    }
}
Policy candidate(){
    Policy p=radius();
    p.ground=2816;p.firstFive=1616;p.post=6432;p.afterEleven=-3344;p.free=640;
    int d[]={2526,2398,2247,2248,2439,3293,3358,4216,4478,4814,5693,5533,5711,5711,5963,9840,7498,7563,8764,9020,10494,10861,12011,12090,11231,12214,11535,11279,10108,10271,9209,12184,11559};
    copy(begin(d),end(d),p.d.begin()+1);return p;
}
Policy nextTurn(){
    Policy p=radius();
    p.ground=2768;p.firstFive=384;p.post=7248;p.afterEleven=-4464;p.free=928;
    int d[]={-946,-754,2535,1960,2391,3709,3150,3352,3982,4558,5085,5517,7583,7119,8283,8640,9050,10267,9452,11532,11086,10941,12747,12538,12479,11942,10783,11871,10156,11775,10761,9528,9463};
    copy(begin(d),end(d),p.d.begin()+1);return p;
}
void find(float first,int steps,int seed,int iters){
    Policy best=seed>20?nextTurn():seed%4==0?radius():seed%4==1?plan271():seed%4==2?candidate():phases();
    gen.seed(seed);
    for(int step=0;step<=steps;step++){
        float s=first-(seed>20?.0625f:.125f)*step;
        auto m=middle::cell(s);
        double least=1e9;
        Policy keep=best;int possible=0,complete=0;
        for(int i=-32768;i<32768;i+=16){
            M u;
            if(!exitAt(m,slide303(m,i,1),u))continue;
            ++possible;
            Policy p=best;p.ground=i;
            auto err=turn::cost(m,p);
            if(err<1e9)++complete;
            if(err<least){least=err;keep=p;}
        }
        printf("speed %.6f exits %d finishes %d prior cost %.6f ground %d\n",s,possible,complete,least,keep.ground);
        if(!possible)break;
        Policy p=keep;
        double e=least;
        for(int trial=0;trial<iters;trial++){
            auto d=p;
            if(pick(4)==0||e==1e9)d.ground+=16*(pick(47)-18);
            for(int j=pick(3);j>=0;j--)change(d);
            double v=turn::cost(m,d);
            if(v>=1e9)continue;
            if(v<116.95&&corners(s,d)){p=d;e=v;break;}
            if(v<least){least=v;keep=d;}
            double temp=max(.05,1.-double(trial%5000)/5000.);
            if(v<=e||pick(1000)<1000*exp((e-v)/temp)){p=d;e=v;}
            if(trial%5000==4999){p=keep;e=least;}
        }
        printf("best score %.4f ",e);show(m,p);fflush(stdout);
        if(!corners(s,p))break;
        best=p;
    }
}
}
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    if(argc==3&&string(argv[2])=="trial")turn::trace(270.25,turn::nextTurn());
    else if(argc==3&&string(argv[2])=="fixed"){
        for(bool project:{false,true}){
            fixed271::trial(project,true,{269.625f,270.25f,turn::nextTurn(),1417});
        }
    }
    else if(argc==5)turn::find(atof(argv[2]),160,atoi(argv[3]),atoi(argv[4]));
    else {
        further::verify(270.5f,turn::candidate(),1410,4,48,true);
        further::verify(270.25f,turn::nextTurn(),1417,4,48,true);
    }
}
