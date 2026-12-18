// How much can a single supplied direction do at the true signed speed?
// Use side1198.cpp's .1508 rows, without any later changes.
#include "../late-1042/search/motion.h"



struct Pair {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float) {
        if(q && r==50 && prev && (id==1034 || id==1038)) pair=true;
        prev=q && r==50 && id==903;
    }
};



int main(int argc,char **argv) {
    init();
    for(int i=1;i<argc;++i) {
        ifstream in(argv[i]);assert(in);
        int id,n;
        M p;
        vector<pair<int,M>> origins;
        while(in>>id>>n>>p.x>>p.y>>p.z>>p.s>>p.a>>p.f){
            assert(p.f==1508);
            origins.push_back({id,p});
        }
        long long hits=0, air=0, good=0;
        #pragma omp parallel for schedule(dynamic) reduction(+:hits,air,good)
        for(int k=0;k<int(origins.size());++k){
            for(int a=-32768;a<32768;++a) {
                auto [line,m]=origins[k];
                m.a=a;
                for(int j=1;j<=5;++j){
                    Pair obs;
                    int w=frame(m,obs);
                    if(obs.pair){
                        ++hits;
                        if(w==-1) {
                            ++air;
                            if(m.s>0 && m.x>=919) {
                                ++good;
                                #pragma omp critical
                                {
                                    printf("candidate %d yaw %d step %d",line,a,j);
                                    m.print();puts("");
                                }
                            }
                        }
                        break;
                    }
                    if(w<0)break;
                }
            }
        }
        printf("%s rows %zu tested %zu pair %lld air %lld good %lld\n",
               argv[i],origins.size(),origins.size()*65536,hits,air,good);
        fflush(stdout);
    }
}
