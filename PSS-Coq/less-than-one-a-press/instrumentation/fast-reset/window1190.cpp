// Discrete time budgets from the fast rear departure. The trials below
// supply a position after a turn. They do not assume a prior wall hit.
#include "../late-1042/search/motion.h"

struct Query {
    int prev=0, pair=0, quarter=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if(q&&r==50&&prev==903&&(id==1034||id==1038)){
            pair=id;quarter=q;
        }
        prev=q&&r==50?id:0;
    }
};
constexpr float fast=376.783966064453125f;
constexpr float x0=1826.552490234375f,z0=-5925.45947265625f;
M pos(float s,int a){return {x0,-2260.350341796875f,z0,s,a,1507};}

struct Hits {
    int n=0,pairs=0,air=0,keep=0,side=0;
    double best=1e9;
    M start{},end{};
    void test(M m,double score){
        ++n;
        M b=m;
        for(int k=1;k<=5;k++){
            Query obs;
            int w=frame(m,obs);
            if(obs.pair){
                ++pairs;
                if(w!=-1)return;
                ++air;
                if(m.x<919)return;
                ++keep;
                if(score<best){best=score;start=b;end=m;side=obs.pair;}
                return;
            }
            if(w)return;
        }
    }
    void report(int h){
        printf("%d %d %d %d %d",h,n,pairs,air,keep);
        if(keep){
            printf(" %.9f %d",best,side);
            start.print();end.print();
        }
        puts("");
    }
};
void deadlines(){
    // One representative per yaw bin for direct approaches.
    for(int n=43;n<=49;n++){
        Hits exact;
        for(int a=-32768;a<32768;a+=16)
            exact.test(pos(fast-(n-1),a),abs(int(s16(a+12784))));
        exact.report(n);
    }
    const Tri &w=ts[1190];
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int n=43;n<=49;n++){
        Hits r;
        for(int a=-14592;a<=-12000;a+=16){
            // Intersect the reverse ray from the vicinity of T11 with
            // the displaced 1190 plane, then scan a strip on either side.
            double t=(919*w.x-5600.5*w.z+w.o-50)/(w.x*sn(a)+w.z*cs(a));
            float center=-5600.5-t*cs(a);
            for(int off=-768;off<=768;off++){
                float z=center+off/128.f;
                M m{(50-w.o-w.z*z)/w.x,-2150,z,fast-(n-1),a,0};
                m.f=floorAt(m.x,m.y,m.z,m.y);
                if(m.f!=1507)continue;
                r.test(m,hypot(m.x-x0,m.z-z0));
            }
        }
        #pragma omp ordered
        r.report(n);
    }
}
// Scan every binary32 speed in an interval contained in [256,512).
void precise(){
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int a=-12960;a<=-12608;a+=16){
        Hits r;
        int first=-1,last=-1,blocks=0;
        for(int i=327*32768;i<=335*32768;i++){
            float s=i/32768.f;
            int old=r.keep;
            r.test(pos(s,a),s);
            if(r.keep>old){
                if(i!=last+1)++blocks;
                if(first<0)first=i;
                last=i;
            }
        }
        #pragma omp ordered
        {
            r.report(a);
            if(blocks)printf("ranges %d %d %d %.12f %.12f\n",blocks,first,last,first/32768.,last/32768.);
        }
    }
}
int main(){
    init();deadlines();precise();
}
