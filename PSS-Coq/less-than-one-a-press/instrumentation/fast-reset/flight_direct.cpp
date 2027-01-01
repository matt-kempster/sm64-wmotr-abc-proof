// Recheck direct coarse overlaps with a fixed landing update, a fixed
// rebound update (zero if none), and yaw labels carried between steps.
// Each band still encloses many controls. No result is a controller path.
#define FLIGHT_CENSUS_LIBRARY
#include "flight_census.cpp"
namespace direct1033 {
using namespace census;
using narrow1033::Band;
using Bands=vector<Band>;
struct Check {
    census::Engine engine;
    int width,goal;
    long long hardCount=0;
    // At this update retain separately the states that kept flying
    // and those that made their first rebound. At N only a landing on
    // the small patch at the specified heading can contribute.
    bool step(const Group &g,const Bands &src,int t,int n,int f,
              Bands *air,Bands *bounce){
        int a=g.a-512-t*513,b=g.b+512+t*513;
        bool found=false;
        for(int l=a&-width;l<=b;l+=width){
            int h=l+width-1;
            if(distanceTo(l,h,face)>513*(n-t))continue;
            engine.s.clear();
            Arc arc;
            for(const auto &r:src){
                int lo=max(l,r.low-513),hi=min(h,r.high+513);
                bool pass=false;
                for(int j=lo&~15;j<=hi;j+=16){
                    int left=max(j,lo),right=min(j+15,hi);
                    if(left>right)continue;
                    int k=max(0,gap(g.a,g.b,left,right)-512);
                    int k1=gap(r.low,r.high,left,right);
                    int end=distanceTo(left,right,face);
                    int v=min(g.u+payoff(t,k),r.peak+payoff(1,k1));
                    int u=goal-payoff(n-t,end);
                    if(u>v)continue;
                    arc.admit(j,left,right,v,u);pass=true;
                }
                if(pass)for(auto &[key,p]:r.pos)engine.s.addCell(key,p);
            }
            if(engine.s.ids.empty())continue;
            Band landed{arc.low,arc.high,arc.peak,{}};
            engine.advance(engine.s,arc,dy(f,t-f),f?-2350:-2640,hardCount,
                [&](Step c,int id,int k){
                    if(t==n){
                        if(id==1033 && patch(c) && (f||ts[id].y<=.9848078f||n==1))
                            found=true;
                    }else if(bounce&&ts[id].y>=.9848077f&&
                             (c.y+shift(t,n-t)).meets(y))add(landed.pos,k,c);
                });
            if(found)return true;
            if(!landed.pos.empty())bounce->push_back(move(landed));
            if(air&&!engine.s.ids.empty()){
                Band moving{arc.low,arc.high,arc.peak,{}};
                for(int k:engine.s.ids)moving.pos.emplace(k,engine.s.p[k]);
                air->push_back(move(moving));
            }
        }
        return false;
    }
    void run(const Saved &a,FILE *out){
        auto &g=a.g;
        int tested=0,hits=0,peak=0;
        hardCount=0;
        for(int n=1;n<=30;n++){
            if(cost(g,n,false)<goal)continue;
            bool ok[31]={},overlap[31]={};
            int last=0;
            for(int f=0;f<n;f++){
                I delta=f?shift(0,f)+shift(f,n-f):shift(0,n);
                if(!(g.area.y+delta).meets(y))continue;
                ok[f]=true;last=f?max(last,f):n;tested++;
            }
            Bands cur={{g.a-512,g.b+512,g.u,a.cells}};
            for(int t=1;t<=last&&!cur.empty();t++){
                Bands next,rebound;
                if(step(g,cur,t,n,0,t<last?&next:nullptr,t<n&&ok[t]?&rebound:nullptr))
                    overlap[0]=true;
                cur.swap(next);
                for(int j=t+1;j<=n&&!rebound.empty();j++){
                    Bands more;
                    if(step(g,rebound,j,n,t,j<n?&more:nullptr,nullptr))
                        overlap[t]=true;
                    rebound.swap(more);
                }
            }
            for(int f=0;f<n;f++)if(ok[f]){
                fprintf(out,"%d,%d,%d,%d,%d,%d,%d,%d\n",a.i,a.f,goal,width,
                        f,n,cost(g,n,false),overlap[f]);
                if(overlap[f]){hits++;peak=max(peak,cost(g,n,false));}
            }
        }
        assert(tested>0);
        fflush(out);
        printf("group %d tests %d overlap %d upper %d hard %lld\n",a.i,tested,hits,peak,hardCount);
        fflush(stdout);
    }
};
}
int main(int argc,char**argv){
    using namespace direct1033;
    assert(argc>=5);
    link1033::affineContacts=true;
    edge1033::prepare();
    sweep::setupBands();
    for(int n=1;n<=30;n++)sweep::reach[n]=hull(sweep::reach[n],sweep::shift(0,n));
    for(int n=0;n<=30;n++)for(int k=0;k<=513*n;k++)allRail::inc(n,k);
    auto archive=census::input(argv[1]);
    direct1033::Check c;
    c.engine.walls=true;c.goal=atoi(argv[3]);c.width=atoi(argv[4]);
    assert(c.goal>=246000&&c.goal<=310000);
    // Band zero selects the fast pooled direct screen for the full
    // archive. Input and output match the direct part of flight_census.
    if(c.width==0){
        assert(argc==5);
        FILE *out=fopen(argv[2],"wx");assert(out);
        fprintf(out,"group,floor,goal,direct,bounce,landing,hard\n");
        c.engine.goal=c.goal;
        for(auto &a:archive){
            census::Report r;
            c.engine.fly(a.g,a.cells,0,r);
            fprintf(out,"%d,%d,%d,%d,%d,%d,%lld\n",
                    a.i,a.f,c.goal,r.direct,r.db,r.dn,r.hits[0]);
            fflush(out);
        }
        assert(!ferror(out)&&fclose(out)==0&&wide==0);
        printf("optional lists %lld\n",optionalLists);
        return 0;
    }
    assert(argc>=6&&c.width>=16&&c.width<=8192&&!(c.width&(c.width-1)));
    FILE *out=fopen(argv[2],"wx");assert(out);
    fprintf(out,"group,floor,goal,band,bounce,landing,budget,overlap\n");
    for(int i=5;i<argc;i++){
        int id=atoi(argv[i]);
        auto p=find_if(archive.begin(),archive.end(),[=](auto &a){return a.i==id;});
        assert(p!=archive.end());
        c.run(*p,out);
    }
    assert(!ferror(out)&&fclose(out)==0&&wide==0);
    printf("optional lists %lld\n",optionalLists);
}
