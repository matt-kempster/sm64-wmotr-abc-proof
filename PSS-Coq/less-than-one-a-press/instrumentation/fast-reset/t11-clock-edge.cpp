// Verify the low-speed steering programs around the quarter 85 gate.
// Only static flight states and the archived camera sequence are used.
#define QUARTER85_LIBRARY
#include "t11_quarter85.cpp"
namespace edge85 {
using namespace bridge;
const Choices edge[]={
    {3157,{0,-2442,-1062,-45,1722,2844,4116,5004,5579,6565,7603,8286,8741,9384,9307,9831,10008,10422,10503,10697,11302,11333,11076,-4410,-2281,644,5434,8857,10999,11898,12697,12202,12298,11704,11211,11659,11254,10919,10456,10454,9514,8297,7672,7242,5160,4472,4997,3748,4310,3257,3542,1333,1321,1252,295,1702,-23,536,537,}},
    {3157,{0,-2442,-1062,-45,1511,2844,4340,5004,5579,6616,7601,8284,8739,9382,9305,9788,10008,10422,10503,10919,11048,11333,11076,-4410,-2281,644,5434,8857,10999,11945,12635,12086,12292,11803,11211,11659,11333,10917,10377,10454,9514,8297,7672,7242,5160,4472,4997,3748,4310,3257,3542,1333,1321,1252,295,1702,-23,536,537,}},
};
const float high[]={268.20001220703125f,268.209991455078125f};
struct Finish {
    bool neutral=false;
    int bins=0,cameras=0;
    double radius=0;
};
Finish finish(const Run& r,bool show=false){
    Finish s;
    s.neutral=neutral(r,s.radius,show);
    bool ok[4096]={};
    double worst=0;
    int bin=-1;
    for(int j=0;j<4096;j++){
        auto t=r;Costs m{};
        if(!t.step(59,j*16,m)||m.total||!hit(t,true))continue;
        s.bins++;
        ok[j]=true;
        worst=max(worst,hypot(t.m.x+6385.,t.m.z-5770.));
        if(bin<0)bin=j;
    }
    // Test all four cardinal full-stick choices under every camera yaw.
    vector<int> a;
    for(auto [x,y]:vector<pair<int,int>>{{0,127},{0,-127},{127,0},{-127,0}}){
        a.push_back(angle(-float(raw(y)),float(raw(x))));
    }
    for(int cam=-32768;cam<=32767;cam++){
        bool pass=false;
        for(int k:a)pass|=ok[uint16_t(k+cam-r.m.a)>>4];
        s.cameras+=pass;
    }
    if(show){
        printf("neutral %d full bins %d first %d four cameras %d worst radius %.9f\n",s.neutral,s.bins,bin,s.cameras,worst);
        if(bin>=0){
            auto t=r;Costs m{};assert(t.step(59,bin*16,m)&&!m.total&&hit(t,true));
            printf("turn %d endpoint",bin*16);t.m.print();puts("");
        }
    }
    return s;
}
void verify(int n){
    auto c=edge[n];Turns raw{};
    auto q=middle::cell(high[n]);q.x-=256/16384.f;q.z+=64/2048.f;
    Run r{};
    assert(exitAt(q,slide303(q,c.g,1),r.m));
    for(int i=0;i<=58;i++){
        int yaw=i?r.m.a:stored,cam=i?flight::ref[i-1].camera:landingCamera,d=i?c.d[i]:c.g;
        raw[i]=s16(yaw+d-cam);
        auto [x,y]=pad.at(raw[i]);
        float sx=flight::raw(x),sy=flight::raw(y),len=sqrtf(sx*sx+sy*sy);assert(len>=64);
        sx*=64.f/len;sy*=64.f/len;
        assert(s16(angle(-sy,sx)+cam-yaw)==d);
        if(i)assert(r.step(i,d));
    }
    for(const Turns *control:{(const Turns*)nullptr,(const Turns*)&raw}){
        int total=0,passes=0;
        float one=INFINITY,four=INFINITY,zero=INFINITY;
        for(float v=259.89111328125f;v<=high[n];v=nextafterf(v,INFINITY)){
            total++;
            bridge::Result b{};
            if(!test58(v,c,-256,64,control,b))continue;
            passes++;
            auto s=finish(b.r);
            if(s.bins&&v<one)one=v;
            if(s.cameras==65536&&v<four)four=v;
            if(s.neutral&&v<zero)zero=v;
            if(isfinite(zero)&&isfinite(four))break;
        }
        printf("program %d raw %d scanned %d through-58 %d first %.15f all cameras %.15f neutral %.15f\n",n,!!control,total,passes,one,four,zero);
        assert(isfinite(one));
        for(float v:{one,four,zero}){
            if(!isfinite(v))continue;
            bridge::Result b{};
            printf("first test at %.15f\n",v);
            assert(test58(v,c,-256,64,control,b,!!control));
            finish(b.r,!!control);
        }
    }
}
}
#ifndef CLOCK_EDGE_LIBRARY
int main(int argc,char**argv){
    assert(argc==2);init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    for(int n=0;n<int(sizeof edge85::edge/sizeof *edge85::edge);n++)edge85::verify(n);
}
#endif
