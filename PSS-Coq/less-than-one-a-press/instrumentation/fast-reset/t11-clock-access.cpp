// Compare nine controller replays from the PSS window with the three
// finite q84 sets, not with the older patch near X 691.
#define CLOCK_LIBRARY
#include "t11-clock.cpp"
namespace clocktest {
Turns fixed;
bool try58(float speed,P p,bool rawInput,Run& r,double& cost){
    M q=middle::cell(speed);q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    Costs m{};
    if(!exitAt(q,slide303(q,p.h.g,1.f),r.m))return false;
    for(int i=1;i<=58;i++){
        int d=rawInput?s16(fixed[i]+flight::ref[i-1].camera-r.m.a):p.d[i];
        auto old=m.total;
        if(!r.step(i,d,m)||m.total>116||(i==22&&m.total!=0)||(i>34&&m.total!=old))return false;
        if(i==34&&(r.b!=34||r.quarter!=1||r.bounce.f!=1417))return false;
        if(i==51&&(r.ff!=51||!live(r.atFreefall)))return false;
        if(r.m.z>=5653)return false;
    }
    cost=m.total;
    return true;
}
int finalBins(const Run&r,double &worst){
    int n=0;worst=0;
    for(int j=0;j<4096;j++){
        auto t=r;Costs m{};
        if(!t.step(59,j*16,m)||m.total||!hit(t,true))continue;
        worst=max(worst,hypot(t.m.x+6385.,t.m.z-5770.));n++;
    }
    return n;
}

struct Observer {
    string route;
    int sample,floor,facing;
    double x,y,z,speed,dx,dy,dz;
};
vector<Observer> rail,air;
void archive(const char *path){
    ifstream f(path);assert(f);
    int down=0,up=0;
    string s;
    while(getline(f,s)){
        if(s.rfind("run ",0)==0){
            down+=s.find(" True ")!=string::npos;
            up+=s.find(" False ")!=string::npos;
        }
        auto k=s.find("['butt slide', 1033, ");
        if(k==string::npos)k=s.find("['butt slide air', 1511, ");
        if(k==string::npos)continue;
        Observer m{};
        istringstream name(s);name>>m.route>>m.sample;
        auto r=s.substr(s.find(',',k)+1);replace(r.begin(),r.end(),',',' ');
        istringstream row(r);
        row>>m.floor>>m.x>>m.y>>m.z>>m.speed>>m.facing>>m.dx>>m.dy>>m.dz;
        assert(row);
        (m.floor==1033?rail:air).push_back(m);
    }
    printf("paired archives %d/%d grounded on 1033 %zu air over 1511 %zu\n",down,up,rail.size(),air.size());
    assert(up==9&&down==up&&rail.size()==11&&air.size()==4);
}
using Points=vector<pair<int,int>>;
void nearestTo(const char*label,const Points& pts,float v){
    auto t=middle::cell(v);assert(t.f==1033&&t.a==-13863);
    printf("%s points %zu target speed %.15f velocity %.9f %.9f yaw %d stored %d camera %d\n",label,pts.size(),v,v*sn(t.a),v*cs(t.a),t.a,stored,landingCamera);
    for(auto bank:{rail,air}){
        double horizontal=1e8,spatial=1e8,h2=1e8,fast=0;Observer pick{};int i=0,j=0;
        for(auto& m:bank){
            fast=max(fast,m.speed);
            for(auto [a,b]:pts){
                double dx=m.x-(t.x+a/16384.), dz=m.z-(t.z+b/2048.), dy=m.y-t.y;
                double d=hypot(dx,dz),l=hypot(d,dy);
                horizontal=min(horizontal,d);
                if(l<spatial){spatial=l;h2=d;pick=m;i=a;j=b;}
            }
        }
        assert(horizontal==h2&&spatial>0);
        auto m=pick;
        printf("floor %d nearest %s %d index %d %d horizontal %.9f spatial %.9f gap %.9f yaw gap %d speed %.9f fastest %.9f\n",m.floor,m.route.c_str(),m.sample,i,j,horizontal,spatial,v-m.speed,abs(int(s16(t.a-m.facing))),m.speed,fast);
        printf("position %.9f %.9f %.9f facing %d velocity %.9f %.9f\n",m.x,m.y,m.z,m.facing,m.dx,m.dz);
    }
}
void compare(P p,float v,size_t expected){
    auto q=middle::cell(v);
    q.x+=p.i/16384.f;q.z+=p.j/2048.f;
    Run r;assert(exitAt(q,slide303(q,p.h.g,1.f),r.m));
    for(int i=1;i<=58;i++){
        fixed[i]=s16(p.d[i]+r.m.a-flight::ref[i-1].camera);
        assert(pad.count(fixed[i]));
        assert(r.step(i,p.d[i]));
    }
    Points whole,worked;
    for(int i=-256;i<=256;i++)for(int j=-64;j<=64;j++){
        whole.emplace_back(i,j);p.i=i;p.j=j;
        Run a,b;double u,z;
        bool one=try58(v,p,false,a,u),two=try58(v,p,true,b,z);
        assert(one==two);if(!one)continue;
        assert(a.m.x==b.m.x&&a.m.z==b.m.z&&a.m.y==b.m.y&&a.m.s==b.m.s&&a.m.a==b.m.a&&a.vy==b.vy);
        double worst;
        assert(finalBins(a,worst)==4096);
        worked.emplace_back(i,j);
    }
    assert(worked.size()==expected);
    nearestTo("patch",whole,v);nearestTo("program",worked,v);
}
void run(){
    compare(cheaper(),268.89971923828125f,173);
    P p=cheaper();p.d={0,2188,2243,2389,2394,2649,2725,2979,3302,3907,4376,5079,6219,7031,8342,9332,10404,11845,12628,13630,13782,14330,14678,-8058,-4952,6569,7848,12300,12244,12375,13321,11435,11368,11543,11499,11162,10776,11381,8407,9129,6968,8793,7944,5943,6597,5461,3637,5992,3925,1500,2549,-1229,-212,728,505,1412,1592,3273,2874,0};
    compare(p,268.84356689453125f,16);
    p.j=41;p.d={0,2188,2361,2505,2394,2589,2518,2982,3305,3910,4444,5079,6219,7031,8342,9332,10404,11703,12743,13254,14236,14331,14821,-7673,-5304,6555,7880,12424,11766,13196,12741,11867,12293,12428,10715,10871,11033,10133,8696,9079,6309,7849,7591,6232,6181,5558,3990,5898,4345,1894,3126,-1978,1668,1413,1445,1685,1556,2218,2773,0};
    compare(p,268.840576171875f,94);
}
}
int main(int argc,char**argv){
    assert(argc==3);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    clocktest::archive(argv[2]);clocktest::run();
}
