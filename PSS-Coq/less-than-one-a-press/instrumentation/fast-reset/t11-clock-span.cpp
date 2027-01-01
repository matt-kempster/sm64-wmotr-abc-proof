// Exact paired position masks plus camera choices for the last update.
#define CLOCK_EDGE_LIBRARY
#include "t11-clock-edge.cpp"
namespace edge85 {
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

using State=tuple<float,float,float,float,int,int,float>;
State stamp(Run r){auto [x,y,z,s,a,f]=r.m;assert(r.b==34&&r.quarter==1&&r.ff==51);return {x,y,z,s,a,f,r.vy};}
struct Final{bool hit,neutral;};
void mask(int n,float v,ostream& boxes,ostream& sticks){
    auto c=edge[n];Turns raw{};
    auto t=middle::cell(v);auto q=t;q.x-=256/16384.f;q.z+=64/2048.f;
    Run r{};assert(exitAt(q,slide303(q,c.g,1),r.m));
    for(int i=0;i<=58;i++){
        int yaw=i?r.m.a:stored,cam=i?flight::ref[i-1].camera:landingCamera,d=i?c.d[i]:c.g;
        raw[i]=s16(yaw+d-cam);
        auto [x,y]=pad.at(raw[i]);
        sticks<<n<<','<<i<<','<<cam<<','<<cam<<','<<x<<','<<y<<'\n';
        if(i)assert(r.step(i,d));
    }
    map<State,Final> seen;
    Mask m{},neu{};
    array<bool,4096> common{};common.fill(true);
    int reached=0,pass=0,neutralCount=0,minBins=4096,maxBins=0;
    int lastYaw=0;
    for(int i=-256;i<=256;i++)for(int j=-64;j<=64;j++){
        bridge::Result a{},b{};
        bool yes=test58(v,c,i,j,nullptr,a);
        assert(yes==test58(v,c,i,j,&raw,b));
        if(!yes)continue;
        reached++;auto key=stamp(a.r);
        assert(key==stamp(b.r));
        if(!seen.count(key)){
            array<bool,4096> bins{};
            int count=0;
            for(int k=0;k<4096;k++){
                auto u=a.r;Costs meter{};
                if(!u.step(59,16*k,meter)||meter.total||!hit(u,true))continue;
                bins[k]=true;count++;
            }
            double radius;bool z=neutral(a.r,radius);
            seen.emplace(key,Final{count>0,z});
            if(!count)continue;
            minBins=min(minBins,count);maxBins=max(maxBins,count);
            for(int k=0;k<4096;k++)common[k]&=bins[k];
            if(lastYaw)assert(lastYaw==a.r.m.a);
            lastYaw=a.r.m.a;
        }
        auto f=seen.at(key);
        m[i+256][j+64]=f.hit;neu[i+256][j+64]=f.neutral;
        pass+=f.hit;neutralCount+=f.neutral;
    }
    printf("program %d speed %.15f velocity %.15f %.15f reached %d endpoints %zu full %d neutral %d bins %d..%d common %d\n",n,v,v*sn(q.a),v*cs(q.a),reached,seen.size(),pass,neutralCount,minBins,maxBins,(int)count(common.begin(),common.end(),true));
    assert(pass>0&&(!n?neutralCount==0:neutralCount==pass)&&lastYaw==1290);
    for(int cam=-32768;cam<=32767;){
        int end=cam-1,u=0,w=0;
        for(auto [x,y]:vector<pair<int,int>>{{0,127},{0,-127},{127,0},{-127,0}}){
            int k=angle(-float(flight::raw(y)),float(flight::raw(x)));
            int start=cam;
            while(start<=32767&&common[uint16_t(k+start-lastYaw)>>4])start++;
            if(start-1>end){u=x;w=y;end=start-1;}
        }
        assert(end>=cam);
        sticks<<n<<",59,"<<cam<<','<<end<<','<<u<<','<<w<<'\n';cam=end+1;
    }
    auto a=pack(m,false),b=pack(m,true);if(b.size()<a.size())swap(a,b);
    printf("rectangles %zu\n",a.size());
    for(auto e:a){
        int l=e.l-256,h=e.r-256,k=e.b-64,p=e.t-64;
        printf(" [%d,%d] [%d,%d]\n",l,h,k,p);
        boxes<<n<<','<<v<<','<<v*sn(t.a)<<','<<v*cs(t.a)<<','<<l<<','<<h<<','<<k<<','<<p<<','
          <<t.x+l/16384.<<','<<t.x+h/16384.<<','<<t.y<<','<<t.z+k/2048.<<','<<t.z+p/2048.<<','<<(h-l+1)*(p-k+1)<<'\n';
    }
}
}
int main(int argc,char**argv){
    assert(argc==3);init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    ofstream boxes(string(argv[2])+".csv"),sticks(string(argv[2])+"-sticks.csv");
    boxes<<setprecision(17)<<"program,speed,slide_x,slide_z,i_min,i_max,j_min,j_max,x_min,x_max,y,z_min,z_max,points\n";
    sticks<<"program,move,camera_min,camera_max,stick_x,stick_y\n";
    edge85::mask(0,268.1954345703125f,boxes,sticks);
    edge85::mask(1,268.20782470703125f,boxes,sticks);
    boxes.close();sticks.close();assert(boxes&&sticks);
}
