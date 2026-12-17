// Scan the offset line of 1189 / 1190 near the direct approaches.
// Starting on this line is a supplied condition, with no prior turn.
#include "../late-1042/search/motion.h"
struct Obs {
    int prev=0,pair=0,quarter=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(prev==903&&q&&r==50&&(w==1034||w==1038)){pair=w;quarter=q;}
        prev=q&&r==50?w:0;
    }
};
struct Record {
    int pairs=0, air=0, ok=0, k=0, q=0;
    M best{},end{};
    void test(M start){
        M m=start;
        for(int j=1;j<=5;++j){
            Obs o;
            int w=frame(m,o);
            if(o.pair){
                ++pairs;
                if(w==-1){
                    ++air;
                    if(m.x>=919){
                        ++ok;
                        if(!k||best.s>start.s){
                            k=j;q=o.quarter;best=start;end=m;
                        }
                    }
                }
                return;
            }
            if(w)return;
        }
    }
};
void reached(){
    for(int a=-13200;a<=-12400;a+=16){
        Record r;
        for(int b=320*2048;b<340*2048;b++){
            M m{1826.552490234375f,-2260.350341796875f,-5925.45947265625f,b/2048.f,a,1507};
            r.test(m);
        }
        if(r.pairs){
            printf("%d %d %d %d %d %d",a,r.pairs,r.air,r.ok,r.k,r.q);
            r.best.print();r.end.print();puts("");
        }
    }
}
int main(int argc,char **argv){
    init();
    if(argc==2 && string(argv[1])=="--reached"){reached();return 0;}
    auto &w=ts[1189];
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int a=-14816;a<=-12608;a+=16){
        double t=(919*w.x-5600.5*w.z+w.o-50)/(w.x*sn(a)+w.z*cs(a));
        float z0=-5600.5-t*cs(a);
        Record r;
        int n=0;
        for(int dz=-48;dz<=48;dz++){
            float z=z0+dz/8.f;
            M m{(50-w.o-w.z*z)/w.x,-2150,z,0,a,0};
            m.f=floorAt(m.x,m.y,m.z,m.y);
            if(!m.f || m.z< -6267 || m.z> -5586)continue;
            for(int b=309*32;b<=345*32;b++){
                m.s=b/32.f;
                ++n;r.test(m);
            }
        }
        #pragma omp ordered
        {
            printf("%d %d %d %d %d %d %d",a,n,r.pairs,r.air,r.ok,r.k,r.q);
            r.best.print();r.end.print();puts("");
        }
    }
}
