// A fresh slide reached via an ordinary supported ground quarter.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"

namespace direct {
using namespace flight;
using patch1033::B;
void check(){
    constexpr float y0=-2348.819091796875f;
    constexpr float x0=680.3411865234375f,z0=-5775.42578125f;
    constexpr float low=268.1954345703125f,high=268.25f;
    B x{x0-1/64.f,x0+1/64.f},z{z0-1/32.f,z0+1/32.f};
    int count=0,found=0,valid=0;
    for(auto&t:ts)if(t.id&&t.y>.01f){
        // At the destination Y must already be in (-2427,y0+100].
        // Neither ground probe can end there on a correction
        // (see t11-clock-link). Reassemble its only possible inputs.
        count++;
        B u=x-(B(low,high)*sn(-13863)*.25f)*t.y+B(-.00007f,.00007f);
        B w=z-(B(low,high)*cs(-13863)*.25f)*t.y+B(-.0005f,.0005f);
        for(int i=int(u.l);i<=int(u.h);i++)for(int j=int(w.l);j<=int(w.h);j++){
            if(!t.contains(i,j))continue;
            found++;
            float f=t.floor(i,j);
            printf("source %d (%.9f..%.9f,%.9f..%.9f) cell %d %d Y %.9f\n",
              t.id,u.l,u.h,w.l,w.h,i,j,f);
            if(f> -2427.f&&f<=y0+100.f)valid++;
        }
    }
    printf("triangles %d supporting cells %d height compatible %d\n",count,found,valid);
    assert(count==467&&found==5&&valid==0);
}
}
int main(){init();indexCeilings();direct::check();}
