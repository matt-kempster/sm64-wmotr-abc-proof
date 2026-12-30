// Delayed second landings, spent bounce, no transfer to freefall.
// Inputs are first-rebound records (downward launch phase of lift41).
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "The enclosure checks require assertions and binary32."
#endif
#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
namespace alt {
using namespace late;
using lift::clip;
constexpr int N=60;
struct Source{
    int id,q,age;Goal g;I start,vy;
    float y[4*N+1][2];
    void calc(){
        for(int side=0;side<2;side++){
            float h=side?start.h:start.l,v=side?vy.h:vy.l;
            for(int j=age+1;j<=N;j++){
                if(j>=31)assert(v<=-70.5&&v>=-75);
                if(j>=33)assert(v==-75);
                for(int k=1;k<=4;k++){
                    h+=v*.25f;
                    y[4*(j-1)+k][side]=h;
                }
                v=gravity(v);
            }
            assert(h< -3000);
        }
    }
};
vector<Source> read(const string& dir,const char* logpath){
    auto rows=centers(dir,logpath);
    ifstream in(dir+"/late1541.csv");string line;
    assert(in&&getline(in,line));
    vector<Source> all;
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream ss(line);
        int id,f,age,q;float d,l,h;
        assert(ss>>id>>f>>age>>q>>d>>l>>h);
        auto g=rows.at(id-1);
        assert(f==g.f&&age==g.age&&d>=30&&d<=75);
        auto y=height(f,{g.x-1,g.x+1},{g.z-1,g.z+1});
        auto vy=liftFor(age,{d,75});
        assert(vy.l==l&&vy.h==h&&y.l>=-532);
        all.push_back({id,q,age,g,y,vy,{}});
        all.back().calc();
    }
    assert(all.size()==86);return all;
}
struct Tile{
    int f;
    Step pos;
};
const int Xmin=-600,Xmax=2400,Zmin=-7000,Zmax=2100;
constexpr int scale=96;
vector<Tile> tiles(){
    map<tuple<int,int,int>,Step> db;
    for(int x=Xmin;x<=Xmax;x++)for(int z=Zmin;z<=Zmax;z++){
        for(auto t:grid[box(x,z)].f){
            if(!t->contains(x,z))continue;
            float y=t->floor(x,z);if(y< -2700||y> -1200)continue;
            auto key=make_tuple(t->id,(x-Xmin)/scale,(z-Zmin)/scale);
            auto [it,added]=db.emplace(key,none);
            unite(it->second,{{float(x-(x<=0)),float(x+(x>=0))},y,
                              {float(z-(z<=0)),float(z+(z>=0))}});
        }
    }
    vector<Tile> a;
    for(auto &[k,p]:db)a.push_back({get<0>(k),p});
    return a;
}
// Narrow the previous poll to points with some possible close floor.
// Ignore lookup order, occlusion and any intervening selection requirement.
bool nearby(Step &p){
    Step h=none;
    for(auto &t:ts)if(t.id&&t.y>.01f){
        if(t.high<p.y.l-502||t.low>p.y.h+81)continue;
        auto a=t.v[0],b=t.v[1],c=t.v[2];
        I x=clip({p.x.l-1,p.x.h+1},{float(min({a.x,b.x,c.x})),float(max({a.x,b.x,c.x}))});
        I z=clip({p.z.l-1,p.z.h+1},{float(min({a.z,b.z,c.z})),float(max({a.z,b.z,c.z}))});
        if(x.l>x.h||z.l>z.h)continue;
        bool hit=true;
        for(int j=0;j<3;j++){
            double best=t.k[j]+double(t.dz[j])*(t.dz[j]>=0?x.h:x.l)-double(t.dx[j])*(t.dx[j]>=0?z.l:z.h);
            if(best<0)hit=false;
        }
        if(!hit)continue;
        I y=(x*t.x+z*t.z+t.o)*(-1);
        y={y.l/t.y,y.h/t.y};
        auto cy=clip(p.y,y+I(-80,501));
        if(cy.l>cy.h)continue;
        unite(h,{clip(p.x,x+I(-1,1)),cy,clip(p.z,z+I(-1,1))});
    }
    if(h.x.l>h.x.h)return false;
    p=h;return true;
}
// Same inverse as fresh14.cpp. Skip blocks with no wall at any height
// in the query interval. A possible push moves <=101 along either axis.
struct Candidate{Block wall;int y0,y1;float margin;};
vector<Candidate> candidates;
void indexBlocks(){
    for(auto b:blocks){
        int low=9999,high=-9999;
        for(auto t:*b.walls){
            low=min(low,t->low);high=max(high,t->high);
            assert(abs(t->x)<1.001&&abs(t->z)<1.001);
        }
        candidates.push_back({b,low,high,1+101.f*b.walls->size()});
    }
}
void back(Step &p,float up,float r){
    const Step want=p;
    I h=p.y+up;
    for(auto &a:candidates){
        if(h.l>a.y1||h.h<a.y0)continue;
        auto &b=a.wall;
        if(want.x.l>b.x.h+a.margin||want.x.h<b.x.l-a.margin||
           want.z.l>b.z.h+a.margin||want.z.h<b.z.l-a.margin)continue;
        boxes({b.x,h,b.z},r,*b.walls,want,p);
    }
}
const Arrival bands[]={
    broad,
    {0,0,broad.speed,-24145,-23633},
    {0,0,broad.speed,-23200,-22688},
    {0,0,{305,315},-14800,-13700}
};
struct Bound{
    int first=999,last=0,rev=0,hi=0,rounds=0;
    Step fail=none;I crossing=late::empty;
    bool open()const{return first<=last;}
};
Bound check(Tile t,int q,const vector<Source>&starts,Arrival goal){
    Bound result;
    I target=t.pos.y+I(-80,0);
    vector<I> reach(N+1,late::empty);
    for(auto &s:starts){
        for(int j=s.age+1;j<=N;j++){
            int k=4*(j-1)+q;
            I y(s.y[k][0],s.y[k][1]);
            if(y.meets(target)){
                result.first=min(result.first,j);
                result.hi=max(result.hi,j);
                reach[j]=hull(reach[j],clip(y,target));
            }
        }
    }
    result.last=result.hi;
    // A suffix needing r late polls must pass at least r reverse tests.
    // If some late landings fail, recompute the unsnapped arrival band
    // using the remaining landing times only, then repeat.
    while(result.open()){
        int current=result.last;
        result.rev=0;result.rounds++;
        Step p=t.pos;p.y=late::empty;
        for(int j=result.first;j<=current;j++)p.y=hull(p.y,reach[j]);
        result.crossing=p.y;
        for(int r=0;r<current-30;r++){
            auto dx=component(goal,r,true),dz=component(goal,r,false);
            for(int u=0;u<(r?4:q);u++){
                back(p,30,50);back(p,150,50);
                p.x=p.x-dx;p.z=p.z-dz;
                // A required poll must be on air update >=31. Every
                // surviving source has had at least 27 gravity steps.
                p.y=p.y+I(17.62f,18.76f);
            }
            if(!nearby(p)){result.fail=p;break;}
            result.rev++;
            back(p,30,24);back(p,60,50);
        }
        result.last=min(current,30+result.rev);
        if(result.last==current)break;
    }
    return result;
}
void go(const string &dir,const char* logpath,bool t11){
    indexBlocks();
    auto starts=read(dir,logpath);
    auto grid=tiles();
    if(t11)grid.erase(remove_if(grid.begin(),grid.end(),[](auto t){return t.f<1507||t.f>1515;}),grid.end());
    fprintf(stderr,"%zu landing tiles\n",grid.size());
    puts("band,floor,xlo,xhi,ylo,yhi,zlo,zhi,q,first,hi,last,rounds,max_polls,unsnapped_lo,unsnapped_hi,fail_xlo,fail_xhi,fail_ylo,fail_yhi,fail_zlo,fail_zhi");
    for(int b=t11?3:0;b<(t11?4:3);b++){
        vector<array<Bound,4>> rows(grid.size());
        #pragma omp parallel for num_threads(4) schedule(dynamic)
        for(int k=0;k<int(grid.size());k++)for(int q=1;q<=4;q++){
            rows[k][q-1]=check(grid[k],q,starts,bands[b]);
        }
        for(int k=0;k<int(grid.size());k++)for(int q=1;q<=4;q++){
            auto &r=rows[k][q-1];
            printf("%d,%d",b,grid[k].f);print(grid[k].pos);
            printf(",%d,%d,%d,%d,%d,%d,%.9g,%.9g",q,r.first,r.hi,r.last,r.rounds,r.rev,r.crossing.l,r.crossing.h);
            if(!r.open())print(r.fail);else printf(",,,,,,");
            puts("");
        }
        fflush(stdout);
    }
}
}
#ifndef PSS_LATEALT_LIBRARY
int main(int argc,char**argv){assert(argc==3||(argc==4&&string(argv[3])=="t11"));setup();alt::go(argv[1],argv[2],argc==4);}
#endif
