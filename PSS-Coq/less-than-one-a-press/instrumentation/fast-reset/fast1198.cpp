// Preserve speed from the existing yaw-zero starts. Supply only two
// facings. Stop at the first matching order.
#include "pair1198.h"

struct Seed {string file; int row; M m;};
int main(int argc,char **argv){
    init();
    vector<Seed> seeds;
    set<tuple<float,float,float>> used;
    for(int i=1;i<argc;++i) {
        ifstream in(argv[i]); assert(in);
        M m;
        int row;
        while(in>>row>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f) {
            for(int j=0;j<10 && m.z>4067;++j) if(frame(m)<0)break;
            if((m.f==778 || m.f==782) && m.a==0 && m.s< -370 &&
              used.emplace(m.x,m.z,m.s).second)seeds.push_back({argv[i],row,m});
        }
    }
    printf("%zu unique starts\n",seeds.size());fflush(stdout);
    int late=0, turns=0, orders=0, hits=0, trials=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:late,turns,orders,hits,trials)
    for(int i=0;i<int(seeds.size());++i) {
        M p=seeds[i].m;
        for(int delay=0;delay<=4;++delay){
            if(delay && frame(p))break;
            for(int a=-5856;a<=-5296;a+=8){
                ++trials;
                M m=p;
                m.a=a;
                int stage=0;
                for(int n=1;n<=64;++n){
                    int w=frame(m);
                    if(!w)continue;
                    if(w<0)break;
                    if(!stage && w==997 && m.s<0)stage=1;
                    else if(stage==1 && w==1198)stage=2;
                    else if(stage==2 && w==1191){
                        ++orders;
                        for(int k=1;k<=4;++k){
                            if(frame(m))break;
                            if(m.f!=1508)continue;
                            ++late;
                            for(int yaw=-7680;yaw<=-7152;yaw+=16){
                                M q=m;
                                q.a=yaw;
                                if(frame(q)!=1189)continue;
                                if(hypot(q.x-1899.43042,q.z+5802.00293)>70)continue;
                                ++turns;
                                for(int t=1;t<=5;++t) {
                                    Pair obs;int result=frame(q,obs);
                                    if(obs.pair && result==-1 && q.s>0 && q.x>=919) {
                                        ++hits;
                                        #pragma omp critical
                                        {
                                            printf("%s row %d",seeds[i].file.c_str(),seeds[i].row);
                                            seeds[i].m.print();printf(" delay %d a %d n %d k %d yaw %d",delay,a,n,k,yaw);
                                            m.print();q.print();puts("");fflush(stdout);
                                        }
                                    }
                                    if(result<0)break;
                                }
                            }
                        }
                        break;
                    } else if(stage || n>=45)break;
                }
            }
        }
    }
    printf("trials %d orders %d 1508 %d turns %d hits %d\n",trials,orders,late,turns,hits);
}
