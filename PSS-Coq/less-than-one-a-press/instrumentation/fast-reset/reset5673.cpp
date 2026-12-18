// Single change of facing on the three measured rear resets.
// Run in corner-study with the JP surfaces. Does not simulate air after the drop.
#include "pair1198.h"
struct Row {
    M start, at3618;
};
const Row rows[]={
    {{-5939.2451171875f,-4587,6093.357421875f,-381.6427001953125f,0,1794},
     {-5923,-4423.0888671875f,2339.44775390625f,-371.6427001953125f,0,1410}},
    {{-5939.36572265625f,-4587,6093.375f,-381.625f,0,1794},
     {-5923,-4423.0888671875f,2339.64111328125f,-371.625f,0,1410}},
    {{-5903.3623046875f,-4587,6092.2734375f,-382.7271423339844f,0,1794},
     {-5903.3623046875f,-4421.9541015625f,2327.543701171875f,-372.7271423339844f,0,1410}}
};

void scan(int id) {
    vector<pair<int,M>> points;
    M m=rows[id].start;
    for(int t=3608;fabs(m.s)>300;t++){
        if(t==3618){
            auto a=rows[id].at3618;
            assert(tie(a.x,a.y,a.z,a.f,a.s,a.a)==tie(m.x,m.y,m.z,m.f,m.s,m.a));
        }
        points.emplace_back(t,m);
        int w=frame(m);
        if(w<0)break;
    }
    long long steps=0,hits=0,falls=0,east=0,positive=0,early=0;
    #pragma omp parallel for reduction(+:steps,hits,falls,east,positive,early) schedule(dynamic)
    for(int i=0;i<int(points.size());i++){
        auto [t,z]=points[i];
        for(int a=-32768;a<=32767;a++){
            M p=z; p.a=a;
            for(int u=t+1;fabs(p.s)>300;u++){
                Pair obs;
                int f=frame(p,obs);
                steps++;
                if(obs.pair){
                    hits++;
                    if(f==-1){
                        falls++;
                        if(p.x>=919){
                            east++;
                            if(p.s>0)positive++;
                            if(t<=3636)early++;
                            #pragma omp critical
                            {
                                printf("candidate %d %d %d %d",id,t,a,u);p.print();puts("");
                            }
                        }
                    }
                }
                if(f<0)break;
            }
        }
    }
    printf("row %d start 3608 last %d trials %zu steps %lld pair_updates %lld drops %lld x919 %lld positive %lld through3636 %lld\n",
       id,points.back().first,points.size()*65536,steps,hits,falls,east,positive,early);
    fflush(stdout);
}
int main(){
    init();
    for(int i=0;i<3;i++)scan(i);
}
