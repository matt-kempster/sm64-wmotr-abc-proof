// Which yaw-zero rear exits could reach 1008 at exactly -333.211304?
#include "../late-1042/search/motion.h"
int main() {
    init();
    constexpr float v=377.2113037109375f;
    float z=6475;
    for(int q=0;q<4;q++) z-=v/4;
    const int scale=2048, lo=-7536*scale, hi=-5178*scale;
    vector<int> hits(hi-lo+1);
    #pragma omp parallel for schedule(dynamic,1024)
    for(int i=lo;i<=hi;i++) {
        float x=float(i)/scale;
        M m{x,-4587,z,-v,0,1795};
        for(int j=1;j<=44;j++) {
            int w=frame(m);
            if(w<0) break;
            if(j==44 && (w==1008 || w==1009) && m.s==-(v-44)) hits[i-lo]=w;
        }
    }
    int total8=0;
    for(int i=lo;i<=hi;) {
        int w=hits[i-lo], j=i;
        while(j<hi && hits[j+1-lo]==w) ++j;
        if(w) printf("%d %.10f %.10f %d\n",w,float(i)/scale,float(j)/scale,j-i+1);
        if(w==1008) {
            assert(i==-5997*scale && j==-5973*scale);
            total8+=j-i+1;
        }
        i=j+1;
    }
    assert(total8==49153);
}
