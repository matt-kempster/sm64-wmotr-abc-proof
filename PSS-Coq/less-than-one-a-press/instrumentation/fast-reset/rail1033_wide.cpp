// Work backward from the entire 1033 support to one ordinary rebound.
// Inputs are the archived deceleration returns, not supplied gameplay states.
#define RAIL1033_EDGE_LIBRARY
#include "rail1033_edge.cpp"
namespace wide1033 {
using namespace launch1585;
using namespace ground1033;
constexpr int maxTimes=130, bottomY=-2800, topY=-200, binsY=topY-bottomY+1;
constexpr int desired=302000;
// Use the wider second threshold only for the optional timer fall.
constexpr int normalGain=1414, timerGain=1800;
constexpr int landMin=desired-timerGain;
struct Flight { int f,n,q; I bounce,start; };
struct Release { M m; int t; Step p; int cap; };
vector<Flight> trials;
vector<Release> releases;
int idx(float y){return clamp(int(floor(y))-bottomY,0,binsY-1);}
int most[binsY],need[binsY];

void times(){
    // First leg drops D before its last movement. The second starts
    // with half the post-gravity impact speed, directed upwards.
    double D=0;
    for(int f=1;f<=60;f++){
        double h=min(18.75,double(f-1)),D2=0;
        if(f==60)assert(-325-D-h+81 < -2700);
        for(int n=1;n<=70;n++){
            double u=min(18.75,n-1-min(9.375,.5*f));
            for(int q=1;q<=4;q++){
                float shift=D2+q*u;
                I b(-2358+shift-81,-2266+shift+1);
                assert(b.l>-2700);
                if(n==70)assert(b.l>-240);
                I start=b+I(D+h-81,D+4*h+1);
                if(start.l> -325)continue;
                assert(start.l>=bottomY&&b.l<=-240);
                trials.push_back({f,n,q,b,start});
                int i=idx(start.l);
                most[i]=max(most[i],n+f);
            }
            D2+=4*u;
        }
        D+=4*h;
    }
    for(int i=1;i<binsY;i++)most[i]=max(most[i],most[i-1]);
    fill_n(need,binsY,maxTimes+1);
    cost.resize(maxTimes+1);
    for(int n=1;n<=most[binsY-1];n++){
        for(int k=0;k<=min(513*n,32768);k++){
            int v=boost(n,k)-1347*n;
            if(n>1&&k<int(cost[n-1].size()))assert(v>=cost[n-1][k]);
            cost[n].push_back(v);
        }
    }
    assert(most[binsY-1]<=62);
}
void collect(const char *where){
    filesystem::current_path(where);
    auto records=readStarts();assert(records.size()==402571);
    int rows=0,active=0;
    for(auto &b:records){
        M m=b.m;
        for(int t=b.t+1;t<=3795&&abs(m.s)>=240;t++){
            if(frame(m)<0)break;
            rows++;
            assert(m.y+238 < -325 && abs(m.s)<=401 && abs(m.s)>=239);
            if(m.s<0||m.y+238<bottomY)continue;
            int k=max(0,abs(int(s16(m.a-ground1033::Exit::center)))-1024);
            int n=most[idx(m.y+238)];
            if(n==0||k>513*n||m.s+11+.16*n<landMin/1000.-.01)continue;
            M a=m;
            wall(a.x,a.y+60,a.z,50,0);
            wall(a.x,a.y+30,a.z,24,0);
            float y;a.f=floorAt(a.x,a.y,a.z,y);assert(a.f);
            int cap=edge1033::first(a);
            if(cap+cost[n][k]<landMin)continue;
            active++;
            Step p=late::none;
            auto z=edge1033::heights(a,false,true,&p);
            if(z.l>z.h||z.h<bottomY)continue;
            n=most[idx(z.h)];
            if(n==0||k>513*n||cap+cost[n][k]<landMin)continue;
            int l=0;
            while(l+1<n){
                int mid=(l+n)/2;
                if(513*mid>=k&&cap+cost[mid][k]>=landMin)n=mid;else l=mid;
            }
            assert(valid(p)&&p.y.l==z.l&&p.y.h==z.h);
            releases.push_back({m,n,p,cap});
            for(int i=idx(z.l);i<=idx(z.h);i++)need[i]=min(need[i],n);
        }
    }
    assert(rows==27125855 && edge1033::overflow==0);
    printf("Ground endpoints %d, coarsely compatible %d, possible drop and duration %zu\n",rows,active,releases.size());
}
// Bounds for individual wall queries. Over all X and compatible
// query heights, allow every negative-Z push in the cell.
double minusZ[dim];
void bounds(){
    for(int j=0;j<dim;j++)for(int i=0;i<dim;i++){
        double sum=0;
        const auto &list=grid[i+dim*j].w;
        assert(list.size()<128);
        for(auto t:list)if(t->low<=-1300&&t->high>=-2800&&t->z<0)
            sum+=-double(t->z)+.00005;
        minusZ[j]=max(minusZ[j],sum);
    }
}
double probe(double z,int radius,bool inverse=false){
    double out=z;
    for(int j=0;j<dim;j++){
        double lo=(j<<bits)-8192;
        double d=2*radius*minusZ[j]+.1;
        if(inverse){
            if(lo-1<=z+d)out=max(out,min(z+d,lo+128));
        }else if(lo+128>=z)out=min(out,max(z,lo-1)-d);
    }
    return out;
}
using Rail=ground1033::Exit;
pair<double,double> compare(Step p,Flight c,int a,int cap,bool timer){
    assert(p.y.h<=-1451&&c.bounce.l>=-2700&&c.bounce.h+200+151<=-1300);
    int total=c.f+c.n;
    assert(total<=62&&landMin-160*total>=290000);
    // A wrapped detour would cost more turn than the full flight.
    assert(65536-abs(a-Rail::center)>1024+513*total);
    auto quarter=[&](int i){
        int lo=max(a-512-513*i,Rail::lo-513*(total-i));
        int hi=min(a+512+513*i,Rail::hi+513*(total-i));
        assert(lo<=hi&&lo>=-32768&&hi<32767);
        double z=1e6;
        for(int v=lo&~15;v<=hi;v+=16){
            // Charge the minimum turn to and from the entire trig bin.
            int k=max({0,a-v-15-512,v-a-512});
            int l=max({0,Rail::lo-v-15,v-Rail::hi});
            int top=cap+cost[i][k];
            if(top+cost[total-i][l]+(timer?timerGain:normalGain)<desired)continue;
            double s=cs(v);
            z=min(z,s*(s>=0?290.:top*.001)/4-.01);
        }
        assert(z<1e5);
        return z-(timer&&i>=31?2.51:0.);
    };
    double z=p.z.l,low=1e6;
    for(int i=1;i<=c.f;i++){
        z=probe(probe(z,50),24);
        double d=quarter(i);
        for(int j=1;j<=4;j++){
            z=probe(probe(z+d,50),50);
            if(i==c.f)low=min(z,low);
        }
    }
    double high=-5543;
    for(int i=total;i>c.f;i--){
        double d=quarter(i);
        for(int j=1;j<=(i==total?c.q:4);j++)high=probe(probe(high,50,true),50,true)-d;
        high=probe(probe(high,24,true),50,true);
    }
    return {low,high};
}
// Combine surviving releases by total duration, keeping the largest
// launch-speed cap, the entire yaw hull and all possible departure points.
struct Group {
    int a=32767,b=-32768,cap=0;
    Step p=late::none;
    vector<Flight> list;
    void add(int yaw,int s,Step box,Flight c){
        a=min(a,yaw);b=max(b,yaw);cap=max(cap,s);
        late::unite(p,box);
        list.push_back(c);
    }
};
// Keep each X strip separate through every wall query. A merge
// within the strip may overstate the possible change in Z.
struct Strips {
    static constexpr int width=32, count=16384/width;
    vector<Step> bins=vector<Step>(count,late::none);
    void add(Step p){
        crop(p);if(!valid(p))return;
        auto bin=[](float x){return clamp((int(floor(x))+8192)/width,0,count-1);};
        for(int i=bin(p.x.l);i<=bin(p.x.h);i++){
            float a=i*width-8192;
            late::unite(bins[i],{clip(p.x,I(a,a+width)),p.y,p.z});
        }
    }
    void push(int y,int r){
        Strips out;
        for(auto p:bins)if(valid(p)){
            for(float z=floor(p.z.l);z<=p.z.h;z+=width){
                Step q={p.x,p.y,clip(p.z,I(z,z+width))};
                bool ok=edge1033::walls(q,y,r);assert(ok);
                out.add(q);
            }
        }
        *this=out;
    }
};
int near(int total,const Group &g){
    assert(total<=30&&-10000<=g.a&&g.b<=-9000);
    int until=0,remaining=0;
    for(auto c:g.list)until=max(until,c.f);
    printf("duration %d timing and yaw pairs %zu facing %d..%d cap %d",total,g.list.size(),g.a,g.b,g.cap);
    g.p.show();puts("");
    Strips path;path.add(g.p);
    for(int i=1;i<=until;i++){
        I dx=late::empty,dz=late::empty;
        for(int v=(g.a-512-513*i)&~15;v<=g.b+512+513*i;v+=16){
            int k=max({0,g.a-v-15-512,v-g.b-512});
            int l=max({0,Rail::lo-v-15,v-Rail::hi});
            int top=g.cap+cost[i][k];
            if(l>513*(total-i)||top+cost[total-i][l]+normalGain<desired)continue;
            I speed(290.f,top*.001f+.005f);
            dx=hull(dx,speed*sn(v));dz=hull(dz,speed*cs(v));
        }
        assert(dx.l<=dx.h&&dz.l<=dz.h);
        path.push(60,50);path.push(30,24);Strips contact;
        Step land=late::none;
        for(int j=1;j<=4;j++){
            Strips next;
            for(auto p:path.bins)if(valid(p)){
                p.x=p.x+dx*.25f+I(-.01f,.01f);
                p.z=p.z+dz*.25f+I(-.01f,.01f);
                p.y=p.y-min(18.75f,float(i-1))+I(-.002f,.002f);
                next.add(p);
            }
            next.push(150,50);next.push(30,50);
            path=next;
            for(auto p:path.bins)if(valid(p)){contact.add(p);late::unite(land,p);}
        }
        if(!valid(land))break;
        land.y=land.y+I(-1,81);
        I by=late::empty;
        for(auto c:g.list)if(c.f==i)by=hull(by,c.bounce);
        if(by.l>by.h)continue;
        land.y=clip(land.y,by);
        Step rev=late::none;
        set<int> ids;
        double least=1e6;int closest=0;
        if(valid(land))for(auto &t:tiles)if(ts[t.id].y>=.9848077f&&land.y.meets(t.b.y)){
            late::unite(rev,t.b);
            if(!land.x.meets(t.b.x))continue;
            for(auto p:contact.bins)if(valid(p)&&p.x.meets(t.b.x)){
                double gap=max(double(t.b.z.l)-p.z.h,double(p.z.l)-t.b.z.h);
                if(gap<least){least=gap;closest=t.id;}
                if(p.z.meets(t.b.z))ids.insert(t.id);
            }
        }
        printf(" f %d",i);land.show();
        if(valid(rev))printf(" max flat Z %.2f",rev.z.h);
        else printf(" no height fit");
        if(closest)printf(" nearest floor %d strip gap %.4f",closest,least);
        else if(valid(rev))printf(" no X fit");
        for(int id:ids)printf(" possible %d",id);
        puts("");
        if(!ids.empty())for(auto c:g.list)remaining+=c.f==i;
    }
    return remaining;
}
void check(const char *where){
    edge1033::prepare();alt::indexBlocks();
    ground1033::Exit e;e.setup();
    assert(reverseCheck()>0);
    auto gain=ground1033::Exit::projection(ground1033::Exit::lo,ground1033::Exit::hi).second;
    assert(gain+30==normalGain);
    times();
    printf("Triple count %zu longest %d slope %d\n",trials.size(),most[binsY-1],gain);fflush(stdout);
    collect(where);
    int over=0;
    map<int,Step> takeoff;
    bounds();map<int,int> counts,left;map<int,double> least;
    int flat=0,jobs=0;
    cost[0]={0};map<int,Group> groups;
    for(auto c:trials){
        int n=c.n+c.f;
        int threshold=*min_element(need+idx(c.start.l),need+idx(c.start.h)+1);
        if(n<threshold)continue;
        bool found=false;
        for(auto &t:tiles)if(ts[t.id].y>=.9848077f&&t.b.y.meets(c.bounce)){
            found=true;break;
        }
        if(!found)continue;
        flat++;found=false;
        map<int,Step> cases;map<int,int> cap;
        for(auto &r:releases){
            if(r.t>n||!r.p.y.meets(c.start))continue;
            int k=max(0,abs(int(s16(r.m.a-ground1033::Exit::center)))-1024);
            if(r.cap+cost[n][k]+(n>30?timerGain:normalGain)<desired)continue;
            found=true;cap[r.m.a]=max(cap[r.m.a],r.cap);
            late::unite(cases.emplace(r.m.a,late::none).first->second,r.p);
            auto a=takeoff.emplace(r.m.a,late::none);
            late::unite(a.first->second,r.p);
        }
        if(!found)continue;
        for(auto [a,p]:cases){
            auto [low,high]=compare(p,c,a,cap[a],n>30);
            int k=a==-4196?1:2;counts[k]++;
            if(k==2)groups[n].add(a,cap[a],p,c);
            least.emplace(k,1e6);
            least[k]=min(least[k],low-high);if(low<=high)left[k]++;
        }
        if(n>30)over++;
        jobs++;
    }
    printf("Flat %d timed %d yaws %zu longer than 30 updates %d\n",flat,jobs,takeoff.size(),over);
    for(auto [k,num]:counts)printf("%s pairs %d after Z only %d minimum signed Z gap %.5f\n",
        k==1?"Facing -4196":"Other facings",num,left[k],least[k]);
    fflush(stdout);int remains=0;
    for(auto &[n,g]:groups)remains+=near(n,g);
    assert(edge1033::overflow==0);
    printf("Remaining timing and yaw pairs %d\n",remains+left[1]);
    assert(jobs>0&&remains==0&&left[1]==0);
}
}
int main(int argc,char **argv){ if(argc!=2)return 2;wide1033::check(argv[1]); }
