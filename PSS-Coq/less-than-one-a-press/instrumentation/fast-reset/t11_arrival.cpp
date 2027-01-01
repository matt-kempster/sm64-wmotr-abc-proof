// Invert the last ordinary airborne butt slide into the low-cost 1033 patch.
// See docs/t11-arrival.md for the contract with RailCut.v.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Keep assertions and normal binary32 arithmetic.
#endif
#define TWIN1510_LIBRARY
#include "twin1510.cpp"

namespace before1033 {
using namespace twin;
twin::Test goal={{{680.3255615234375f,680.3568115234375f},-2348.819091796875f,
                  {-5775.45703125f,-5775.39453125f}},{268,269},-13936,-13600};
const I depths[]={{0,14},{14,50},{50,70},{70,79.02f}};

// A fresh slide needs a drop on the last ground quarter. If this
// was quarter one, the support may precede the frame's body probes.
// If a previous quarter already moved, allow its support directly.
// Grant both choices. No ground direction or camera is prescribed.
V supports(Step p,float high){
    V candidates;
    for(auto z:full(full({p},60,50,2,0,0),30,24,2,0,0)){
        float b=(high+1.f)*.25f+.05f;
        z.x=z.x+I(-b,b);
        z.z=z.z+I(-b,b);
        insert(candidates,z);
    }
    auto before=full(full(candidates,30,24,2,0,0),60,50,2,0,0);
    for(auto z:before)insert(candidates,z);
    return candidates;
}

// Contain both original supplied descents and specifically recover
// the measured 1510 support from the 1033 landing on air 2, quarter 1.
void reference(){
    twin::controls();
    twin::Test older={{691.2091064453125f,-2347.314453125f,-5777.87744140625f},
                301.09320068359375f,-13863,-13863};
    Step takeoff={919.082275390625f,-2369.000244140625f,-5597.662109375f};
    auto landing=twin::goals[0].goal;
    bool ok=false;
    for(auto p:twin::run(older,1,2,1,older.goal.y.l-takeoff.y.l+1,2)){
        if(!subset(takeoff,p)||!canDrop(p))continue;
        V prior=supports(p,older.speed.h+2.86f*2);
        if(!contains(prior,landing))continue;
        for(const auto &t:tiles)if(t.id==1510&&subset(landing,t.b))ok=true;
    }
    assert(ok);
    puts("Reference +301.0932007 landing retained with its earlier 1510 support");
}

void recent(bool bounce){
    int cells=0,predecessors=0,possible=0,overlaps=0;
    for(int n=1;n<=9;n++){
        Step h=none;
        int before=possible;
        for(int q=1;q<=4;q++)for(int f=0;f<(bounce?10:1);f++)for(I d:depths){
            ++cells;
            I lift=bounce?I(f,min(9.375f,f+1.f)):I(0);
            for(auto p:twin::run(goal,q,n,I(n-1)-lift,d,n)){
                ++predecessors;
                if(!bounce&&!canDrop(p))continue;
                ++possible;
                unite(h,p);
                V source=bounce?V{p}:supports(p,goal.speed.h+2.86f*n);
                for(auto s:source)for(const auto &t:tiles){
                    if(bounce&&ts[t.id].y<.9848077f)continue;
                    if(valid(cut(s,t.b)))++overlaps;
                }
            }
        }
        if(valid(h)){
            printf("%s n %d pre-support boxes %d hull",bounce?"rebound":"launch",n,possible-before);
            h.show();puts("");
        }
    }
    printf("1..9 %s cells %d predecessors %d before support %d overlaps %d\n",
           bounce?"rebound":"launch",cells,predecessors,possible,overlaps);
    assert(overlaps==0);
}

struct Cut {
    int trials=0,refined=0;
    double low=1e10;
    // Last nine movements only. Charge no timer costs. Split the
    // heading if an interval touches the barrier. Keep both halves.
    void check(twin::Test g,int q,I fall,I depth){
        trials++;
        auto v=twin::run(g,q,10,fall,depth,9);
        double bound=1e10;
        for(auto p:v)bound=min(bound,axis(p));
        if(bound<=10550&&g.a1-g.a0>=32){
            refined++;
            for(int a=g.a0;a<=g.a1;a+=32){
                twin::Test piece=g;
                piece.a0=a;piece.a1=min(g.a1,a+31);
                check(piece,q,fall,depth);
            }
            return;
        }
        low=min(low,bound);
    }
};

// Sensitivity at the same landing coordinates, around the other
// recording's speed. RailCut.history fixes its final speed at 268..269.
// Repeat the direction inequality numerically for this separate case.
void high(){
    goal.speed={300,302};goal.a0=-13872;goal.a1=-13857;
    double slack=1e10;
    for(int j=9;j<=35;j++){
        // A generous [262,407] covers all speeds through j=35.
        assert(goal.speed.l-.16*j>=262&&goal.speed.h+2.86*j<=407);
        for(int a=(goal.a0-513*j)&~15;a<=goal.a1+513*j;a+=16){
            double w=double(cs(a))-2.*sn(a);
            for(int v:{262,407})slack=min(slack,v*w-(740-32*j));
        }
    }
    assert(slack>1);
    printf("Sensitivity +300..302 yaw -13872..-13857 direction slack %.6f\n",slack);
}
// Inverse distances for the final uncorrected quarter, holding the
// earlier reference height fixed only for this comparison. This is
// not a necessary condition for different heights or prior actions.
void measured(){
    auto &wall=ts[1034];
    auto distance=[&](float x,float z,float v){
        double px=double(x)-double(sn(-13863)*v)*.25;
        double pz=double(z)-double(cs(-13863)*v)*.25;
        double d=wall.x*px+wall.z*pz+wall.o;
        assert(wall.inside(px,-2369.000244140625f+30,pz));
        printf("1034 offset before last quarter at +%.8f X %.8f Z %.8f = %.9f\n",v,px,pz,d);
        return d;
    };
    assert(distance(691.2091064453125f,-5777.87744140625f,301.09320068359375f)>49.999);
    assert(distance(680.3411865234375f,-5775.42578125f,301.09320068359375f)<43);
    assert(distance(680.3411865234375f,-5775.42578125f,268.25f)<38);
}

// Allow *every* y on 1033 inside a +/-4 square, even when paired
// with a different X/Z. This weakens the rejection.
void nearby(){
    auto &g=goal.goal;
    goal.a0=-13872;goal.a1=-13857;
    g.x={676.3411865234375f,684.3411865234375f};
    g.z={-5779.42578125f,-5771.42578125f};
    int count=0;
    for(int x=int(g.x.l);x<=int(g.x.h);x++)
    for(int z=int(g.z.l);z<=int(g.z.h);z++)if(ts[1033].contains(x,z)){
        g.y=hull(g.y,ts[1033].floor(x,z)); ++count;
    }
    assert(count==45);
    printf("Neighbourhood +268..269 yaw -13872..-13857 columns %d, Y %.12f to %.12f\n",
           count,g.y.l,g.y.h);
    measured();
}
void check(bool fast,bool local){
    setup();
    if(fast)high();
    if(local)nearby();
    alt::indexBlocks();
    for(const auto& t:ts)if(t.id&&abs(t.y)<.01f)
        assert(abs(t.o)<20000&&abs(t.x)<1.001&&abs(t.z)<1.001);
    for(float r:{50.f,24.f})Barrier{r,10550}.check();
    launch1585::build();
    reference();
    // A landing from elsewhere cannot reach this patch just by the
    // next frame's body probes. Test the last nonempty probe.
    for(int up:{30,60}){
        Inverse probe;
        probe.run(goal.goal,up,up==60?50:24,.25f,0,0);
        assert(probe.contacts.empty());
    }
    puts("No new arrival via post-landing body probes");
    recent(false);
    recent(true);
    fflush(stdout);
    Cut c;
    // On movement 10 the least possible fall is 9-9.375.
    // Fall >=26.75 saturates all nine reversed movements.
    for(int f=-1;f<27;f++)for(int q=1;q<=4;q++)for(I d:depths)
        c.check(goal,q,I(f,f+1),d);
    printf("10..36 trials %d subdivided %d P lower %.9f\n",c.trials,c.refined,c.low);
    assert(c.trials==448+c.refined*11&&c.low>10550&&c.low<1e9);
    // On 37 or later the last seven movements have all reached
    // terminal fall and need the support check at timer >30.
    int open=0;
    for(int q=1;q<=4;q++)for(I d:depths)
        open+=twin::run(goal,q,37,35,d,7).size();
    printf("37+ terminal cells 16 open %d\n",open);
    assert(!open);
}
}
int main(int argc,char**argv){
    string request=argc==2?argv[1]:"";
    assert(argc==1||(argc==2&&(request=="--high"||request=="--near")));
    before1033::check(request=="--high",request=="--near");
}
