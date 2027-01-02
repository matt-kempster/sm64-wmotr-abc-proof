// Reverse the in-bounds, uninterrupted freefall suffix into the measured
// 1033 patch. No wall-count or wall-distance limit. See docs/t11-join.md.
#define T11_FALL_LIBRARY
#include "t11_fall.cpp"

namespace join7 {
using namespace fall1033;

// Weaker than default t11_fall: permit every failed ledge grab and
// every bonk, to isolate the position-only collision contradiction.
using airprobe::invert;

// Wider than the surviving q11 requirement, for the independent diagnostic.
const Step required{{1893.8f,1904.1f},{-2280.6f,-2274.7f},{-6135.5f,-6120.2f}};

int solve(int n,int q,I depth,bool trace=false,V* survivors=nullptr){
    Step p=goal.goal;
    p.y=p.y-depth;
    V v={p};
    for(int r=0;r<6;r++){
        auto dir=motion(r);
        I dy=-min(18.75f,float(n-1-r));
        int k=r?4:q;
        for(int i=0;i<k;i++){
            int quarter=4*(n-1-r)+k-i;
            if(trace){
                printf("air %d.%d q%d need",n-r,k-i,quarter);hull(v).show();puts("");
                if(quarter==11)assert(subset(hull(v),required));
            }
            // Forward order is high then low. Invert low, then high.
            v=invert(invert(v,30,50,trace),150,50,trace);
            if(trace&&quarter==11)assert(v.empty());
            V tmp;
            for(auto u:v){
                u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
                crop(u);if(!valid(u))continue;
                if(i<k-1&&!freeAir(u))continue;
                insert(tmp,u);
            }
            v=tmp;
            if(i==k-1){
                // The two pre-motion body probes run in this opposite
                // order in the reverse calculation.
                v=invert(invert(v,30,24,trace),60,50,trace);
                tmp.clear();for(auto u:v)if(freeAir(u))insert(tmp,u);
                v=tmp;
            }
            if(v.empty())return quarter;
            if(v.size()>24)v={hull(v)};
        }
    }
    if(survivors)*survivors=v;
    return 0;
}

// Diagnostic only. Treat the required output as if it were an intended
// location with no correction. Verify the actual probe order, sign test
// and all integer floor lookups. The exclusion above does not need a
// hypothesis about the ledge test succeeding.
void diagnostic(){
    Step p=required;
    Vec v=motion(4);
    I gap=late::empty,d1=gap,d2=gap,dot=gap;
    int tot=0;
    constexpr float tol=.25f;
    for(float x=p.x.l;x<=p.x.h;x+=tol)
    for(float z=p.z.l;z<=p.z.h;z+=tol){
        Step a{{x,x+tol},p.y,{z,z+tol}};
        for(int i=cell(int(a.x.l));i<=cell(int(a.x.h));i++)
        for(int j=cell(int(a.z.l));j<=cell(int(a.z.h));j++){
            Side s[128];auto &walls=grid[i+j*dim].w;bool clear=true;
            Step w{{-8192,8192},a.y,{-8192,8192}};
            int u=hits({a.x,a.y+150,a.z},50,walls,w,s,clear);
            assert(u==0&&clear);
            int n=hits({a.x,a.y+30,a.z},50,walls,w,s,clear);
            assert(n==1&&!clear&&s[0].u==975&&s[0].count==1);
            auto &f=ts[975];assert(f.y==0);
            I dx=s[0].x-a.x,dz=s[0].z-a.z;
            I dp=hull(dx*(v.x.l*4),dx*(v.x.h*4))+hull(dz*(v.z.l*4),dz*(v.z.h*4));
            dot=hull(dot,dp);assert(dp.h<0);
            d1=hull(d1,a.x*f.x+a.z*f.z+f.o);
            d2=hull(d2,s[0].x*f.x+s[0].z*f.z+f.o);
            I lx=s[0].x-f.x*60.f,lz=s[0].z-f.z*60.f;
            for(int px=int(lx.l);px<=int(lx.h);px++)
            for(int pz=int(lz.l);pz<=int(lz.h);pz++)
            for(int py=int(a.y.l+160);py<=int(a.y.h+160);py++){
                float h=-11000;
                int id=floorAt(px,py,pz,h);
                assert(id==1177&&h-a.y.h>100);
                gap=hull(gap,I(h)-a.y);tot++;
            }
        }
    }
    assert(tot>0&&d1.h<23.52f&&d2.l>49.65f&&gap.l>116.81f);
    printf("q11 no-push hypothesis: upper none, lower 975, distance [%.6f,%.6f] -> [%.6f,%.6f]\n",
           d1.l,d1.h,d2.l,d2.h);
    printf("dot [%.6f,%.6f], floor 1177 [%.6f,%.6f] above, repeated lookups %d\n",
           dot.l,dot.h,gap.l,gap.h,tot);
}
// Independent suffix comparison for the long-flight barrier. No ledge
// or bonk is required to terminate the action. Short flights instead
// use the direct forward test in t11_forward_join.cpp.
void six(){
    setup();alt::indexBlocks();launch1585::build();
    V rows[10][4][4];
    #pragma omp parallel for num_threads(4) schedule(dynamic) collapse(3)
    for(int n=16;n<=25;n++)for(int q=1;q<=4;q++)for(int d=0;d<4;d++)
        solve(n,q,depths[d],false,&rows[n-16][q-1][d]);
    puts("n,q,depth,box,xlo,xhi,ylo,yhi,zlo,zhi");
    int count=0;
    for(int n=16;n<=25;n++)for(int q=1;q<=4;q++)for(int d=0;d<4;d++){
        auto &v=rows[n-16][q-1][d];
        assert(v.empty()==(d>=2));
        if(!v.empty())count++;
        int b=0;
        for(auto p:v){
            assert(axis(p)>10126&&p.y.l> -2145);
            printf("%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",n,q,int(depths[d].l),
                   b++,p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
        }
    }
    assert(count==80);
}
void check(bool extend){
    setup();alt::indexBlocks();launch1585::build();
    for(int a=goal.a0;a<=goal.a1;a++){
        assert(sn(a)==sn(goal.a0)&&cs(a)==cs(goal.a0));
        assert(sn(a+16384)==cs(a)&&cs(a+16384)==-sn(a));
    }
    int cut=solve(7,4,depths[0],true);
    assert(cut==11);
    diagnostic();
    printf("n, then landing quarters 1-4. Each column lists depth bands 0-14,14-50,50-70,70-79.02.\n");
    printf("Numbers give the air quarter where the reverse set empties; 0 = open after six movements.\n");
    int open=0;
    #pragma omp parallel for num_threads(4) schedule(dynamic) ordered
    for(int n=7;n<=(extend?25:7);n++){
        int s[4][4];
        for(int q=1;q<=4;q++)for(int j=0;j<4;j++)s[q-1][j]=solve(n,q,depths[j]);
        #pragma omp ordered
        {
            printf("%2d",n);
            for(auto &u:s){
                printf(" /");
                for(int k:u){
                    if(n==7)assert(k);
                    if(!k)open++;
                    printf(" %2d",k);
                }
            }
            puts("");fflush(stdout);
        }
    }
    if(extend)printf("n8-25+ terminal classes: closed %d open %d\n",18*16-open,open);
}
}
int main(int argc,char**argv){
    if(argc==2&&string(argv[1])=="--six"){join7::six();return 0;}
    if(argc>2||(argc==2&&string(argv[1])!="--timings"))return 2;
    join7::check(argc==2);
}
