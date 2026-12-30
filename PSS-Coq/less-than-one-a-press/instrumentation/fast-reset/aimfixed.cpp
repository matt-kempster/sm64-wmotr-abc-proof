// Forward enclosure of every remaining last-support cell with the
// reference vector and the recorded 40 airborne movement vectors.
#define AIMLAUNCH_LIBRARY
#include "aimlaunch.cpp"
namespace fixed1585 {
using namespace launch1585;
float dx[41],dz[41];
void trace(const char*path){
    ifstream input(path);string line;
    for(int n=-32;n<=40;n++){
        assert(getline(input,line));
        if(n<=0)continue;
        replace(line.begin(),line.end(),',',' ');istringstream s(line);
        int k,act,a;float x,y,z,v;
        assert(s>>k>>act>>x>>y>>z>>v>>a);
        assert(k==n+32);
        dx[n]=v*sn(a)*.25f;dz[n]=v*cs(a)*.25f;
    }
}
// Keep only cells that can have a drop at takeoff, or can remain
// above the floor in flight. Skip filtering when a rectangle grows.
bool keep(Step &p,bool ground,bool poll=false){
    if(!valid(p))return false;
    if(p.x.w()>9||p.z.w()>9)return true;
    Step ok=late::none;
    assert(p.y.l==p.y.h);
    for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
        float h;
        if(floorAt(x,p.y.l,z,h)&&(poll?p.y.l-h<=500.f:p.y.l>h+(ground?100.f:0.f)))
            unite(ok,cut(p,{span(x),p.y,span(z)}));
    }
    p=ok;return valid(p);
}
bool covers(int q,float ny,Step b){
    // Elementwise binary32 translation is monotone.
    Step p{b.x+(-227.919678f*.25f*ny),b.y,b.z+(-181.855438f*.25f*ny)};
    auto walls=[&](int up,int r){
        if(p.x.w()>32||p.z.w()>32)pushBox(p,up,r);
        else refinedWall(p,up,r);
        crop(p);return valid(p);
    };
    if(!walls(30,24)||!walls(60,50)||!keep(p,true))return false;
    for(int i=1;i<=40;i++){
        if(!walls(60,50)||!walls(30,24))return false;
        if(i>30&&!keep(p,false,true))return false;
        for(int j=1;j<=4;j++){
            p.x=p.x+dx[i];p.z=p.z+dz[i];
            p.y=p.y+max(-18.75f,1.f-i);
            if(!walls(150,50)||!walls(30,50))return false;
            if(i==40&&j==q)return p.x.meets(sx)&&p.z.meets(sz)&&p.y.l<=sy;
            if(!keep(p,false))return false;
        }
    }
    abort();
}
bool fits(int q,int f,int x,int z){
    auto& t=ts[f];
    float h=t.floor(x,z);
    if(!covers(q,t.y,{span(x),h,span(z)}))return false;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        float l=x+i*.25f,r=z-j*.25f;
        if(covers(q,t.y,{{l,l+.25f},h,{r-.25f,r}}))return true;
    }
    return false;
}
void run(const char *path){
    ifstream input(path);string line;
    assert(input&&getline(input,line));
    int all=0;
    map<tuple<int,int,int>,vector<int>> rows;
    set<tuple<int,int,int>> cells;
    while(getline(input,line)){
        replace(line.begin(),line.end(),',',' ');istringstream s(line);
        int q,f,z,l,h,a;assert(s>>q>>f>>z>>l>>h>>a);
        if(!a)continue;
        for(int x=l;x<=h;x++){
            all++;
            if(fits(q,f,x,z)){
                rows[{q,f,z}].push_back(x);cells.insert({f,x,z});
            }
        }
    }
    assert(all==20026);
    for(int x=1470;x<=1472;x++)for(int z=-2787+2*(x-1470);z<=-2783;z++)assert(cells.count({1220,x,z}));
    assert(cells.count({1541,1479,-2786}));
    puts("quarter,last_support,z,x_min,x_max");
    for(auto &[key,v]:rows)for(size_t i=0,j;i<v.size();i=j){
        auto [q,f,z]=key;
        j=i+1;while(j<v.size()&&v[j]==v[j-1]+1)j++;
        printf("%d,%d,%d,%d,%d\n",q,f,z,v[i],v[j-1]);
    }
}
}
int main(int argc,char**argv){
    assert(argc==3);setup();fixed1585::trace(argv[1]);fixed1585::run(argv[2]);
}
