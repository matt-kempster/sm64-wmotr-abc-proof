// Vary ground input, rebound timing and independent air turns from 1033.
#define T11_FURTHER_LIBRARY
#include "t11_further.cpp"
namespace bend {
using namespace further;
struct Ground {int g=2768,x=0,y=0;float mag=1;};
struct Plan {
    Ground h;
    Turns d{};
    int i=0,j=0;
};
Plan seed(){
    Plan p;
    p.d={0,-946,-754,2535,1960,2391,3709,3150,3352,3982,4558,5085,5517,7583,7119,8283,8640,9050,10267,9452,11532,11086,10941,12747,12538,12479,11942,10783,11871,10156,11775,10761,9528,9463};
    for(int i=34;i<64;++i)p.d[i]=i<=38?7632:i<=44?7248:i<=47?2784:928;
    return p;
}
vector<Ground> small;
Plan low(){
    Plan p;p.h={2736};p.i=-159;p.j=55;
    p.d={0,92,-146,1571,2047,2433,2444,3164,4151,4469,4441,4764,6262,6278,6265,8182,8358,9010,10880,10663,10459,11093,11761,12303,12484,11952,11605,11672,11201,11117,10407,9874,9594,9906,9604,9280,8098,7825,7787,6512,6158,6153,5668,5485,5640,5355,3825,4072,976,886,816,718,717,727,648,627,560,560,560};return p;
}
Plan smooth(int g){
    Plan p;p.h={g};p.i=-256;p.j=64;
    p.d={0,149,570,1009,1468,1951,2460,2995,3558,4147,4761,5396,6046,6704,7363,8013,8647,9255,9833,10374,10877,11340,11763,12508,12348,12115,11865,11596,11308,10999,10669,10317,9943,9549,9136,8705,8260,7805,7346,6888,6438,6004,5593,5216,4881,4601,4387,4257,343,377,419,472,539,628,754,941,1253,1868,3619};return p;
}
Plan first(){
    Plan p;p.h={2752};p.i=-157;p.j=46;
    p.d={0,181,634,1073,1532,2015,2524,3111,4235,4335,4463,4584,5982,6640,7331,7949,8647,9207,9833,10374,10877,11340,11763,12383,12335,12154,11965,11820,11308,11127,10637,10253,10119,9485,9200,8577,8388,7773,7490,6888,6438,6084,5657,4535,4882,4444,4924,4493,535,825,867,1112,1115,1204,1330,1517,1829,2444,4195};return p;
}
Plan broad(){
    Plan p;p.h={2800};
    p.d={0,181,634,1073,1532,2015,2524,3111,4235,4335,4463,4776,5982,6640,7331,7821,8647,9207,9833,10374,10813,11276,11763,12383,12335,12154,11581,11564,11180,11078,10686,10381,10119,9421,9200,8577,8388,7363,7158,6477,6364,5728,5771,5337,5126,4907,5147,4932,375,665,707,952,955,1044,1170,1357,1669,2284,4035};return p;
}
Plan east(int g){
    Plan p;p.h={g};
    p.d={0,5455,5501,5551,5604,5660,5719,5781,5846,5914,5984,6057,6133,6211,6291,6374,6458,6545,6634,6724,6815,6908,7002,7097,7193,7290,7388,7485,7583,7681,7779,7876,7973,8070,8165,8236,7702,7152,6592,6029,5472,4927,4401,3901,3430,2991,2588,2220,1887,1588,1323,34,35,35,35,35,35,35,35};return p;
}
void partial(){
    for(int x=-69;x<=69;++x)for(int y=-69;y<=69;++y){
        float u=raw(x),v=raw(y),m=sqrtf(u*u+v*v)/64;
        if(m>=1||m==0)continue;
        int g=s16(angle(-v,u)+landingCamera-stored);
        small.push_back({g,x,y,m*m});
    }
    sort(small.begin(),small.end(),[](auto a,auto b){return a.g<b.g;});
}
struct Score{
    double e=1e8,dist=1e8,wall=0;
    Run r{};
    int n=0;
    float minGap=1000;
    bool hit=false;
};
M center;
struct Costs:Meter{
    bool detail=false;
    void touch(int q,float r,int id,float x,float z,float y){
        auto prior=total;
        Meter::touch(q,r,id,x,z,y);
        if(detail)printf("wall %d q%d at %.5f %.5f %.5f change %.6f\n",id,q,x,y,z,total-prior);
    }
};
Score play(float s,const Plan&p,bool project=false,Turns* save=nullptr,const Turns*frozen=nullptr,bool detail=false){
    Run r{};
    Score score;
    M q=center;
    q.x+=p.i/16384.f;q.z+=p.j/2048.f;q.s=s;
    int changes=0;
    auto [g,x,y,mag]=p.h;
    if(project&&mag==1)g=nearest(g,stored,landingCamera,changes);
    if(save)(*save)[0]=project?s16(g+stored-landingCamera):g;
    if(!exitAt(q,slide303(q,g,mag),r.m))return score;
    Costs meter{};meter.detail=detail;
    for(int i=1;i<=63;++i){
        int d=p.d[i];
        if(frozen)d=project?s16((*frozen)[i]+flight::ref[i-1].camera-r.m.a):(*frozen)[i];
        else if(project&&i<=58)d=nearest(d,r.m.a,flight::ref[i-1].camera,changes);
        if(save)(*save)[i]=project?s16(d+r.m.a-flight::ref[i-1].camera):d;
        if(i>58&&project)return score; // no archived camera yaw
        const auto before=meter.total;
        bool bounced=r.b;
        if(!r.step(i,d,meter)){
            if(detail){printf("stopped %d",i);r.m.print();puts("");}
            return score;
        }
        if(bounced&&meter.total!=before)return score;
        if(meter.total>116)return score;
        if(r.ff&&(!live(r.atFreefall)||!r.b))return score;
        if(r.b&&!r.ff){
            float h;
            int f=floorAt(r.m.x,r.m.y,r.m.z,h);
            if(f&&live(f))score.minGap=min(score.minGap,500-(r.m.y-h));
        }
        if(detail){printf("tick %d",i);r.m.print();printf(" costs %.6f\n",meter.total);}
        if(r.b&&r.bounce.f!=1410&&r.bounce.f!=1417&&r.bounce.f!=1585)return score;
        if(r.b&&i>=r.b+19){
            double dx=r.m.x+6385,dz=r.m.z-5770,dy=max(0.,max(-4424.-r.m.y,r.m.y+4370.01));
            double radius=hypot(dx,dz);
            double err=radius+dy*12;
            if(!r.ff)err+=125+8*max(0.f,score.minGap);
            if(err<score.e){
                score.e=err;score.r=r;score.n=i;score.dist=radius;score.wall=meter.total;
                score.hit=radius<117&&hit(r,true);
            }
            if(score.hit||r.m.z>=5653||i>=r.b+26)break;
        }
    }
    return score;
}
void display(float s,const Plan&p,bool controls=true){
    printf("S %.10f G %d %d %d %.9f pos %d %d\n",s,p.h.g,p.h.x,p.h.y,p.h.mag,p.i,p.j);
    for(bool proj:{false,true}){
        auto a=play(s,p,proj);
        printf("mode %d hit %d err %.5f radius %.4f wall %.4f gap %.4f b %dq%d ff %d n %d",proj,a.hit,a.e,a.dist,a.wall,a.minGap,a.r.b,a.r.quarter,a.r.ff,a.n);
        a.r.bounce.print();printf(" final");a.r.m.print();puts("");
    }
    if(controls){for(int i=1;i<=58;++i)printf("%d%s",p.d[i],i<58?",":"\n");}
    fflush(stdout);
}
thread_local mt19937 rnd;
int draw(int n){return rnd()%n;}
void mutate(Plan&p){
    int j=draw(23),move=(1+draw(4))*(16<<draw(7))*(draw(2)?1:-1);
    int a=1+draw(48),width=1+draw(min(56-a,1<<draw(5)));
    if(j==0){
        if(draw(4)==0){
            auto it=lower_bound(small.begin(),small.end(),p.h.g+move,[](auto h,int g){return h.g<g;});
            int k=int(it-small.begin()),pick=max(0,min(k+draw(80)-40,int(small.size()-1)));
            for(int t=1;t<10;t++){
                int z=max(0,min(k+draw(80)-40,int(small.size()-1)));
                if(small[z].mag>small[pick].mag)pick=z;
            }
            p.h=small[pick];
        }else p.h={s16((p.h.g&~15)+move)};
    }else if(j==1){
        p.i=draw(3)?draw(513)-256:(draw(2)?256:-256);
        p.j=draw(3)?draw(129)-64:(draw(2)?64:-64);
    }else if(j<=4){
        double mean=0;
        for(int i=a;i<a+width;i++)mean+=p.d[i];
        mean/=width;
        double mix=.1*(1+draw(9));
        for(int i=a;i<a+width;i++)p.d[i]+=int(mix*(mean-p.d[i]));
    }else if(j<=6){
        int i=1+draw(45),b=min(47,i+1+draw(7));swap(p.d[i],p.d[b]);
    }else if(j<=18){
        int b=1+draw(49-width);
        for(int i=0;i<width;i++){p.d[a+i]+=move;p.d[b+i]-=move;}
    }else if(j<=20){
        for(int i=48;i<=58;i++)p.d[i]+=move;
    }else{
        for(int i=a;i<a+width;i++)p.d[i]+=move;
    }
}
Plan freeze(float speed,Plan p,bool project,Turns&raw){
    auto a=play(speed,p,project,&raw);
    assert(a.hit&&a.n==58);
    Plan z=p;
    auto q=center;
    q.s=speed;q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    Run r{};
    z.h.g=project?s16(raw[0]+landingCamera-stored):raw[0];
    assert(exitAt(q,slide303(q,z.h.g,z.h.mag),r.m));
    for(int k=1;k<=58;k++){
        z.d[k]=project?s16(raw[k]+flight::ref[k-1].camera-r.m.a):raw[k];
        assert(r.step(k,z.d[k]));
    }
    assert(hit(r,true));
    return z;
}
void check(float s,Plan mask,bool project,bool whole=false){
    Turns raw{};
    Plan p=freeze(s,mask,project,raw);
    display(s,p);
    auto q0=center;q0.s=s;q0.x+=mask.i/16384.f;q0.z+=mask.j/2048.f;
    M start{};
    assert(exitAt(q0,slide303(q0,p.h.g,p.h.mag),start));
    printf("Input");q0.print();printf(" takeoff");start.print();puts("");
    for(bool use:{false,true}){
        if(!project&&use)continue;
        float peak=0;double wall=0;int n=0;bool anchor=false;
        for(int i=-256;i<=256;i++)for(int j=-64;j<=64;j++){
            auto q=p;q.i=i;q.j=j;
            assert(ts[1033].floor(center.x+i/16384.f,center.z+j/2048.f)==center.y);
            auto a=play(s,q,use,nullptr,use?&raw:nullptr);
            if(a.hit&&a.n==58&&a.r.ff==48&&a.r.b==33&&a.r.quarter==4&&a.r.atFreefall==1585&&a.r.bounce.f==1417){
                if(i==mask.i&&j==mask.j)anchor=true;
                n++;peak=max(peak,float(a.dist));wall=max(wall,a.wall);
            }
        }
        printf("frozen %d count %d radius %.9f wall %.8f\n",use,n,peak,wall);
        assert(anchor&&(!whole||n==66177)&&peak<117&&wall<=116);
    }
    if(project){
        assert(mask.h.mag==1);
        for(int i=0;i<=58;i++){
            auto u=pad.at(raw[i]);printf("%s%d(%d,%d)",i?" ":"",i,u.first,u.second);
        }
        puts("");
    }
}
Plan tighten(float,Plan);
void verify(){
    auto a=tighten(270.03125,first());
    a.i=-256;a.j=64;a.d[8]=3364;a.d[11]=5440;
    // Rounding to realizable directions matters here. Freeze both
    // raw sticks and the relative bins those sticks actually deliver.
    constexpr float lip=269.956878662109375f;
    assert(!play(lip,a,false).hit&&play(lip,a,true).hit);
    check(lip,a,true);
    a.d[8]=3700;a.d[11]=5072;
    check(269.9674072265625f,a,true);
    Plan b=broad();
    b.d={0,203,648,1253,1333,1960,2629,3307,3975,3972,4325,5142,5832,6612,7450,7888,8826,9338,9836,10265,10676,11079,11751,12087,12404,11799,11797,11801,11087,11082,10490,10409,9879,9336,9334,8826,8344,7451,7034,6618,6219,5829,5450,5449,5147,5145,5030,4715,375,665,707,952,955,1044,1170,1357,1669,2284,4035};
    check(269.995574951171875f,b,true,true);
}
void thresholds(float s,Plan mask){
    Turns raw{};Plan p=freeze(s,mask,true,raw);
    int best=-1,mid=-1,entire=-1;
    for(int step=-5000;step<3500;step++){
        float v=s+step/32768.f;
        bool all=true;
        for(int i:{0,-256,256})for(int j:{0,-64,64}){
            p.i=i;p.j=j;auto q=play(v,p,true,nullptr,&raw);
            if(!q.hit){all=false;continue;}
            if(best==-1){best=step;printf("first grid point %d %d %.12f\n",i,j,v);}
            if(!i&&!j&&mid==-1){mid=step;printf("first center %.12f\n",v);}
        }
        if(all){entire=step;printf("first grid-wide %.12f\n",v);break;}
    }
    if(entire!=-1)check(s+entire/32768.f,p,true);
}
Plan tighten(float s,Plan p){
    M q=center;q.s=s;q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    Run r{};
    int change=0;
    auto g=nearest(p.h.g,stored,landingCamera,change);
    assert(exitAt(q,slide303(q,g,1),r.m));
    int bin=(r.m.a&~15);
    struct Level {int d=0,prior=-1;double charge=1e9;};
    Level levels[48][16]{};
    levels[0][r.m.a&15].charge=0;
    for(int i=1;i<=47;i++){
        int d=nearest(p.d[i],r.m.a,flight::ref[i-1].camera,change);
        if(!r.step(i,d))return p;
        int goal=r.m.a&~15;
        for(int j=0;j<16;j++){
            auto v=levels[i-1][j]; if(v.prior<0&&i>1)continue;
            int a=bin+j;
            for(int u=-16384;u<=16384;u+=16){
                int t=s16(int(a+512.f*sn(u)));
                if((t&~15)!=goal||(i==22&&t> -8192))continue;
                int diff=0;
                int rawd=nearest(u,a,flight::ref[i-1].camera,diff);
                if(diff)continue;
                double cost=v.charge+(1.-cs(rawd))*(59-i);
                if(cost<levels[i][t&15].charge)levels[i][t&15]={rawd,j,cost};
            }
        }
        bin=goal;
    }
    int j=0;for(int k=1;k<16;k++)if(levels[47][k].charge<levels[47][j].charge)j=k;
    if(levels[47][j].prior<0)return p;
    for(int i=47;i>=1;i--){
        auto t=levels[i][j];assert(t.prior>=0);p.d[i]=t.d;j=t.prior;
    }
    return p;
}
double robust(float speed,Plan p,bool project){
    double e=0;
    for(int i:{256,-256})for(int j:{-64,64}){
        p.i=i;p.j=j;
        auto a=play(speed,p,project);
        if(a.e>=1e8)return 1e8;
        e=max(e,a.e);
    }
    return e;
}
void early(float s,Plan init,bool wide){
    Plan best=init;
    double e=1e8;
    for(int a=1;a<=21;a++)for(int b=22;b>a;b--)for(int u=1;u<=44;u++){
        Plan p=init;
        p.d[a]-=16*u;
        double w=sn(init.d[b])+sn(init.d[a])-sn(p.d[a]);
        if(w>=1||w<=-1)continue;
        int ideal=int(asin(w)*32768/M_PI)&~15;
        for(int dv=-3;dv<=3;dv++){
            p.d[b]=ideal+16*dv;
            double err=wide?robust(s,p,true):play(s,p,true).e;
            if(err<e){best=p;e=err;}
        }
    }
    display(s,best);
    if(e<117)thresholds(s,best);
}
void optimize(Plan init,float first,float step,int count,int seedNum,int iters,bool project,bool wide=false){
    rnd.seed(seedNum);
    for(int t=0;t<count;t++){
        float s=first-t*step;
        Plan p=init,best=p;
        auto assess=[&](Plan q){return wide?robust(s,q,project):play(s,q,project).e;};
        double cost=assess(p),least=cost;
        if(least>=1e8){
            for(int g=0;g<16384;g+=16){
                auto q=p;q.h={g};
                double e=assess(q);
                if(e<least){best=q;least=e;}
            }
            p=best;cost=least;
        }
        int period=5000;
        for(int z=0;z<iters;z++){
            if(z%period==0){p=best;cost=least;}
            Plan q=p;
            for(int k=draw(3);k>=0;--k)mutate(q);
            auto a=play(s,q,project);
            if(wide&&a.e<1e8)a.e=assess(q);
            if(a.e>=1e8)continue;
            if(a.hit&&a.e<115.8){best=q;least=a.e;break;}
            if(a.e<least){least=a.e;best=q;}
            double tmp=(.02+(1.-(z%period)/double(period)))*(.5+.5*((z/period)%4));
            if(a.e<cost||draw(1000000)<1e6*exp((cost-a.e)/tmp)){p=q;cost=a.e;}
        }
        if(wide){best.i=0;best.j=0;}
        display(s,best);
        if(!play(s,best,project).hit)break;
        init=best;
    }
}
}
#ifndef T11_BEND_LIBRARY
int main(int argc,char**argv){
    assert(argc>=2);init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    bend::center=middle::cell(270);bend::partial();
    if(argc>=7){
        int param=argc>7?atoi(argv[7]):0;
        auto start=param==1?bend::tighten(270.03125,bend::first()):
                   param==2?bend::tighten(270.0625,bend::broad()):
                   param<0?bend::east(-param):param?bend::smooth(param):bend::first();
        bend::optimize(start,atof(argv[2]),atof(argv[3]),30,atoi(argv[4]),atoi(argv[5]),atoi(argv[6]),argc>8);
    }
    else if(argc==3&&string(argv[2])=="both"){
        bend::thresholds(270,bend::tighten(270.03125,bend::first()));
        bend::thresholds(270.0625,bend::tighten(270.0625,bend::broad()));
    }
    else if(argc==4&&string(argv[2])=="early"){
        auto a=bend::tighten(270.03125,bend::first());
        a.i=-256;a.j=64;
        bend::early(atof(argv[3]),a,false);
        bend::early(atof(argv[3]),bend::tighten(270.0625,bend::broad()),true);
    }
    else if(argc==4)bend::play(atof(argv[2]),bend::east(atoi(argv[3])),false,nullptr,nullptr,true);
    else if(argc==3&&string(argv[2])=="grid"){
        for(float s=258;s<=269;s+=.25f){
            double least=1e8;int target=-1;
            for(int g=0;g<16384;g+=16){
                auto a=bend::play(s,bend::east(g));
                if(a.e<least){least=a.e;target=g;}
            }
            if(target>=0)bend::display(s,bend::east(target),false);
        }
    }
    else if(argc==3&&string(argv[2])=="dp"){
        auto q=bend::tighten(270.03125,bend::first());
        for(float s:{270.f,270.015625f,270.03125f,270.0625f})bend::display(s,q);
    }
    else if(argc==3&&string(argv[2])=="sweep")bend::thresholds(270.03125,bend::first());
    else if(argc==3)bend::play(270.25,bend::seed(),false,nullptr,nullptr,true);
    else bend::verify();
}
#endif
