// Rebuild exact successful X/Z masks at six fixed program/speed pairs.
// No off-grid or independently combined initial conditions are admitted.
#define QUARTER85_LIBRARY
#include "t11_quarter85.cpp"
namespace cover {
using namespace clocktest;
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

struct Rect {int l,r,b,t;};
using Mask=array<array<bool,129>,513>;
vector<Rect> pack(const Mask& m,bool columns){
    vector<Rect> out;
    map<pair<int,int>,size_t> prior;
    for(int i=0;i<(columns?513:129);i++){
        auto read=[&](int j){return columns?m[i][j]:m[j][i];};
        map<pair<int,int>,size_t> next;
        int end=columns?129:513;
        for(int j=0;j<end;j++){
            if(!read(j))continue;
            int start=j;
            while(j+1<end&&read(j+1))++j;
            auto key=pair{start,j};
            if(prior.count(key)){
                auto k=next[key]=prior.at(key);
                (columns?out[k].r:out[k].t)=i;
            }else{
                next[key]=out.size();
                out.push_back(columns?Rect{i,i,start,j}:Rect{start,j,i,i});
            }
        }
        prior=next;
    }
    Mask seen{};
    for(auto c:out)for(int i=c.l;i<=c.r;i++)for(int j=c.b;j<=c.t;j++){
        assert(!seen[i][j]);seen[i][j]=true;
    }
    assert(seen==m);return out;
}
ofstream boxes,sticks;
void check(const char* label,float speed,P p,int q85=-1){
    bool late=q85>=0;
    auto reference=middle::cell(late?(q85?268.25f:268.41f):speed);
    reference.x+=p.i/16384.f;reference.z+=p.j/2048.f;
    Run base;
    assert(exitAt(reference,slide303(reference,p.h.g,1),base.m));
    for(int n=0;n<=58;n++){
        int d=n?p.d[n]:p.h.g;
        int a=n?base.m.a:stored,c=n?flight::ref[n-1].camera:landingCamera;
        fixed[n]=s16(d+a-c);
        auto [x,y]=pad.at(fixed[n]);
        sticks<<label<<','<<n<<','<<d<<','<<c<<','<<x<<','<<y<<'\n';
        if(n)assert(base.step(n,d));
    }
    sticks<<label<<",59,,,"<<(late?"0,0":"0,127")<<'\n';
    Mask mask{};Points pts;
    auto t=middle::cell(speed);
    for(int i=-256;i<=256;i++)for(int j=-64;j<=64;j++){
        p.i=i;p.j=j;
        auto valid=[&](bool raw){
            if(late){
                bridge::Result out{};double radius;
                if(!bridge::test58(speed,bridge::programs[q85],i,j,raw?&fixed:nullptr,out))return false;
                return bridge::neutral(out.r,radius);
            }
            Run r{};double cost,worst;
            return try58(speed,p,raw,r,cost)&&finalBins(r,worst)==4096;
        };
        bool ok=valid(true);assert(ok==valid(false));
        if(!ok)continue;
        assert(ts[1033].floor(t.x+i/16384.f,t.z+j/2048.f)==t.y);
        mask[i+256][j+64]=true;
        pts.emplace_back(i,j);
    }
    if(pts.empty()){printf("no points %s\n",label);return;}
    auto rects=pack(mask,false),alt=pack(mask,true);
    if(alt.size()<rects.size())swap(rects,alt);
    int x0=512,x1=0,z0=128,z1=0,area=0;
    for(auto c:rects){
        x0=min(x0,c.l);x1=max(x1,c.r);z0=min(z0,c.b);z1=max(z1,c.t);
        int count=(c.r-c.l+1)*(c.t-c.b+1);area+=count;
        boxes<<label<<','<<speed<<','<<c.l-256<<','<<c.r-256<<','<<c.b-64<<','<<c.t-64<<','
             <<t.x+(c.l-256)/16384.<<','<<t.x+(c.r-256)/16384.<<','<<t.y<<','
             <<t.z+(c.b-64)/2048.<<','<<t.z+(c.t-64)/2048.<<','<<count
             <<",1033,butt_slide_fresh,"<<t.a<<','<<stored<<','<<speed*sn(t.a)<<','<<speed*cs(t.a)
             <<','<<landingCamera<<','<<p.h.g<<','<<(late?85:84)<<'\n';
    }
    assert(area==int(pts.size()));
    printf("profile %s rectangles %zu index [%d,%d] [%d,%d] bounding points %d true %d\n",
           label,rects.size(),x0-256,x1-256,z0-64,z1-64,(x1-x0+1)*(z1-z0+1),area);
    nearestTo(label,pts,speed);
    fflush(stdout);
}
void run(const string& prefix){
    boxes.open(prefix+".csv");sticks.open(prefix+"-sticks.csv");assert(boxes&&sticks);
    boxes<<setprecision(17)<<"profile,incoming,i_min,i_max,j_min,j_max,x_min,x_max,y,z_min,z_max,points,floor,action,face_yaw,slide_yaw,slide_vx,slide_vz,camera0,ground_turn,predecessor\n";
    sticks<<"profile,move,relative_turn,camera,stick_x,stick_y\n";
    P p=cheaper();check("q84-first",268.89971923828125f,p);
    p.d={0,2188,2243,2389,2394,2649,2725,2979,3302,3907,4376,5079,6219,7031,8342,9332,10404,11845,12628,13630,13782,14330,14678,-8058,-4952,6569,7848,12300,12244,12375,13321,11435,11368,11543,11499,11162,10776,11381,8407,9129,6968,8793,7944,5943,6597,5461,3637,5992,3925,1500,2549,-1229,-212,728,505,1412,1592,3273,2874,0};
    check("q84-arc",268.84356689453125f,p);
    p.j=41;p.d={0,2188,2361,2505,2394,2589,2518,2982,3305,3910,4444,5079,6219,7031,8342,9332,10404,11703,12743,13254,14236,14331,14821,-7673,-5304,6555,7880,12424,11766,13196,12741,11867,12293,12428,10715,10871,11033,10133,8696,9079,6309,7849,7591,6232,6181,5558,3990,5898,4345,1894,3126,-1978,1668,1413,1445,1685,1556,2218,2773,0};
    check("q84-shift",268.840576171875f,p);
    for(int n:{0,1}){
        auto c=bridge::programs[n];p=cheaper();p.h.g=c.g;p.d=c.d;
        if(n==0)check("q85-0",268.40484619140625f,p,n);
        else{
            check("q85-1",268.246978759765625f,p,n);
            check("q85-1b",268.25f,p,n);
        }
    }
    boxes.close();sticks.close();assert(boxes&&sticks);
}
}
int main(int argc,char**argv){
    assert(argc==4);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    cover::archive(argv[2]);cover::run(argv[3]);
}
