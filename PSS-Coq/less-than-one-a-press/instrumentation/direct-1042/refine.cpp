// Refine the existing prepared +329.107208 launch. Run in the local directory with surfaces.
// The finite sweep optimizes over one pre-1042 X coordinate and forward speed only.
// verify_refined.py replays the selected result in JP and tests the pickup.
#include "../late-1042/search/air.h"

struct Record : Hist {
    int floors[28], used=0;
    void step(int q, float x, float y, float z, int f, float vx, float vz){
        Hist::step(q, x, y, z, f, vx, vz);
        floors[used++] = f;
    }
};

int main(){
    init();
    constexpr float baseX = 1576.0460205078125f, baseSpeed = 336.107208251953125f;
    int solutions = 0;
    for(int k = 400; k >= 0; --k){
        for(int i = -256; i <= 256; ++i){
            M start{baseX + i * 0x1p-13f, -2281.940673828125f, -5506.251953125f,
                    baseSpeed - k * 0x1p-15f, -9790, 1509};
            M m = start;
            Record h;
            if(frame(m,h) != 1042 || frame(m,h) || frame(m,h) || frame(m,h) != 1189) continue;
            if(frame(m,h) || frame(m,h) || frame(m,h) != -1) continue;
            if(h.ii != 4 || !h.pair || h.blocks || m.x <= 919 || !checkAir(m)) continue;
            if(!solutions++){
                printf("first: X step %d, speed steps %d, query (%.9f, %.9f)\nstart",i,k,h.px,h.pz);
                start.print();
                printf("\nlaunch");
                m.print();
                printf("\nfinal leg floors");
                for(int j=16; j<h.used; ++j) printf(" %d",h.floors[j]);
                puts("");
            }
        }
    }
    printf("landing candidates %d\n",solutions);
    return !solutions;
}
