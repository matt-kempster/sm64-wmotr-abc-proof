// Supplied poses only. Run in the same surface-table directory as rory_strip.cpp.
// Compile with -O3 -std=c++17 -ffp-contract=off -fopenmp and the SM64 include path.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

static uint32_t word(float x) { uint32_t v; memcpy(&v,&x,4); return v; }
static float from_word(uint32_t x) { float v; memcpy(&v,&x,4); return v; }
static M incoming(float v) { return {1652.f,-1925.444091796875f,-2614.f,v,-24544,1541}; }
static M corner_pose(float v) { return {1479.9991455078125f,-1942.6053466796875f,-2786.16455078125f,v,-24544,1541}; }

static bool charges(M m) {
    int count=trial(m,315.1f);
    return count>0 && m.s>=315.1f && m.f==1541 && m.x>1478 && m.x<1481 && m.z<-2785;
}
static void show(M m,int u,int pairs){
    printf("%3d  %d  %4d  %17.12f (%16.9f %16.9f %16.9f)\n",u,pairs,m.f,m.s,m.x,m.y,m.z);
}
static void compare(M m,int n){
    const float v=m.s;
    int hits=0;
    for(uint32_t b=word(v)-1;b<=word(v)+73;b++){
        m.s=from_word(b);
        bool ok=charges(m);
        if(ok)++hits;
        if(b<=word(v)||b>=word(v)+72)
            printf("  0x%08x %17.12f %s\n",b,m.s,ok?"charge":"miss");
        assert(ok==(b>=word(v)&&b<=word(v)+72));
    }
    assert(hits==73);
    m.s=v;
    int counts[]={1,2,3,3,3,3,3,3,4};
    show(m,0,0);
    for(int i=1;i<=n;++i) {
        Pin p;
        p.loud=(n==267 && i==9);
        int status=update(m,p);
        assert(status==0);
        int idx=267-n+i;
        if(idx==1)assert(p.quarter==4 && p.last==1050 && p.radius==24);
        assert(p.pairs==(idx<=9?counts[idx-1]:4));
        if (idx==9) assert(m.s==282.6429443359375f);
        if(idx<=9 || i==n)show(m,i,p.pairs);
    }
    assert(m.s==315.20001220703125f && m.f==1541);
}
// Exhaustive speed window at one fixed point and one fixed yaw.
// Fold consecutive qualifying words into intervals without assuming monotonicity.
static void sweep(){
    const uint32_t lo=word(270.f),hi=word(283.f);
    vector<unsigned char> ok(hi-lo+1);
    #pragma omp parallel for num_threads(3) schedule(dynamic,128)
    for(uint32_t i=lo;i<=hi;i++)ok[i-lo]=charges(incoming(from_word(i)));
    unsigned count=0,bands=0;
    for(uint32_t i=0;i<ok.size();) {
        if(!ok[i]){i++;continue;}
        uint32_t j=i;
        while(j<ok.size() && ok[j])j++;
        printf("0x%08x..0x%08x   %.15f..%.15f  %u successes\n",
               i+lo,j-1+lo,from_word(i+lo),from_word(j-1+lo),j-i);
        if(!bands)assert(i+lo==0x438cc0edu && j-i==73);
        count+=j-i;bands++;i=j;
    }
    printf("%u/%zu speeds in %u bands\n",count,ok.size(),bands);
    assert(count==23152 && ok.size()==425985 && bands==8);
}
int main(int argc,char**argv){
    assert(argc==1 || (argc==2 && string(argv[1])=="sweep"));
    init();
    if(argc==2)sweep();
    puts("Start on the road, before the first pair");
    compare(incoming(281.507232666015625f),267);
    puts("Earlier prepared corner pose, before the first update");
    compare(corner_pose(281.6334228515625f),266);
    puts("One continuous brake from farther uphill");
    M m{2263.53759765625f,-1865.080322265625f,-2009.32275390625f,
        281.128662109375f,-24544,1541};
    show(m,0,0);
    for(int i=1;i<=270;++i) {
        Pin p;
        int status=update(m,p);
        assert(status==0);
        assert(p.pairs==(i<=4?0:i==5?2:i<12?3:4));
        if(i<=5||i==12||i==270)show(m,i,p.pairs);
    }
    assert(m.s==315.20001220703125f && m.f==1541);
    return 0;
}
