#pragma once
// Requires the ordinary floating point tables and sn/cs from motion.h.
// Necessary condition on an uninterrupted positive high-speed turn in
// airborne butt slide. No assumption of steering access or spatial fit.
#include "../late-1042/search/motion.h"
#ifdef __FAST_MATH__
#error "The aimturn bounds require ordinary binary32 arithmetic."
#endif
namespace aimturn {
constexpr int max_n=180, half=32768, scale=1<<22;
constexpr double goal=259.492950439453125;
constexpr int goalYaw=-4384;
struct Window {double lo,hi;};
inline int charge[513],budget[max_n+1][half+1],ready=-1;

// All raw magnitudes are <= 1. The full-stick products dominate both
// components for each bin. Adding a float between two integer headings
// cannot round past either integer, so ceil(abs(turn)) bounds the step.
inline void build(int last=max_n) {
    assert(0<=last&&last<=max_n);
    if(ready<0){
        int seen=0;
        for(int i=0;i<65536;i+=16){
            float a=fabsf(sn(i))*512.f, b=fabsf(cs(i))*1.5f;
            assert(a<=512.f&&b<=1.5f);
            int k=int(ceil(a));
            charge[k]=max(charge[k],int(ceil(double(b)*scale)));
            seen=max(seen,k);
        }
        for(int k=512;k>0;k--)charge[k-1]=max(charge[k-1],charge[k]);
        assert(seen==512&&charge[0]==scale*3/2);
        ready=0;
    }
    // For a turn of at least d units in n updates, give this update k
    // and the preceding updates d-k. Larger k than d cannot improve the
    // bound because charge is non-increasing. Ignore sign and wrapping.
    for(int n=ready+1;n<=last;n++){
        int prev=min(half,512*(n-1));
        for(int k=0;k<=512;k++){
            int lim=min(prev,half-k),a=charge[k];
            for(int j=0;j<=lim;j++)
                budget[n][k+j]=max(budget[n][k+j],a+budget[n-1][j]);
        }
        for(int j=1;j<=min(half,n*512);j++)
            assert(budget[n][j-1]>=budget[n][j]);
    }
    ready=max(ready,last);
}
// In this range both rounded stores before the final exact -1 cost
// at most 2^-15 each. Include the representation error of 0.35f.
// A double with the literal .000062 leaves additional slack.
inline Window for_delta(int n,int d,double target=goal){
    assert(0<=n && n<=ready && 0<=d && d<=half);
    if(d>512*n)return {1.,0.};
    double c=target+1.35*n,w=double(budget[n][d])/scale+.000062*n;
    return {c-w,c+w};
}
inline int distance(int yaw,int target=goalYaw){
    int d=(yaw-target)&65535;
    return min(d,65536-d);
}
inline Window window(int n,int yaw){
    return for_delta(n,distance(yaw));
}
inline int maxdelta(int n,double v,double target=goal){
    int l=-1,h=min(half,512*n)+1;
    while(l+1<h){
        int i=(l+h)/2;
        auto w=for_delta(n,i,target);
        if(v>=w.lo&&v<=w.hi)l=i;else h=i;
    }
    return l;
}
// Necessary speed immediately AFTER movement j. This is the speed
// used for the four quarters of that movement, including a partial
// final movement. Inputs are the initial airborne state, not the
// pre-slide state. At j=0, throughYaw must equal the starting yaw.
inline Window both(int n,int j,double startSpeed,int startYaw,int throughYaw){
    assert(0<=j&&j<=n&&n<=ready);
    int d=distance(throughYaw,startYaw);
    if(d>j*512)return {1.,0.};
    auto back=window(n-j,throughYaw);
    double w=double(budget[j][d])/scale+.000062*j,c=startSpeed-1.35*j;
    return {max(c-w,back.lo),min(c+w,back.hi)};
}
} // namespace aimturn
