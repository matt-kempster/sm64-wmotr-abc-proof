// Conditional 1597 bend samples. Bound steering budget from both endpoints.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
namespace bend {
struct Cell{int x,z,a,b;float h,l,u;};
vector<Cell> cells;
void start(const char* path) {
    init();indexCeilings();
    ifstream in(path);string line;
    while(getline(in,line)){
        Cell c{};
        if(sscanf(line.c_str(),"%d,%d,%f,%*d,%d,%d,%f,%f",&c.x,&c.z,&c.h,&c.a,&c.b,&c.l,&c.u)!=7)continue;
        assert(ts[1597].contains(c.x,c.z)&&ts[1597].floor(c.x,c.z)==c.h);
        cells.push_back(c);
    }
    assert(cells.size()==449);
}
struct Costs{
    vector<pair<double,double>> table;
    Costs(){
        for(double w:{.5,.875,1.25,2.,3.,4.,6.,10.,20.}){
            double peak=0;
            for(int t=0;t<65536;t+=16)
                peak=max(peak,1.5*abs(cs(t))+w*abs(sn(t)));
            table.emplace_back(w/512.,peak+1.01*w/512.+.00401);
        }
    }
    pair<float,float> speed(int a,int b,int k){
        int d=max({0,a+23721,-23728-b});
        if(d>513*k)return {1,-1};
        double w=1.51*k;
        for(auto [v,c]:table)w=min(w,k*c-v*d);
        return {float(292.614+1.35*k-w),float(292.616+1.35*k+w)};
    }
} costs;
}
#ifndef PSS_BEND_LIBRARY
int main(int argc,char**argv){
    using namespace bend;
    assert(argc==3);
    start(argv[1]);
    int tries=atoi(argv[2]);
    int total=0,stops[12][6]{},ok=0;
    #pragma omp parallel for reduction(+:total,stops,ok) schedule(dynamic,1)
    for(int index=0;index<(int)cells.size();index++){
        auto c=cells[index];mt19937 rand(4001+index);
        for(int n=0;n<tries;n++){
            int a=c.a+rand()%(c.b-c.a+1);
            auto [l,h]=costs.speed(a,a,32);
            l=max(l,c.l);h=min(h,c.u);
            if(l>h)continue;
            float s=l+(h-l)*(rand()%10000)*.0001f;
            Air m{{c.x+.0001f*(rand()%9997),c.h,c.z+.0001f*(rand()%9997),s,s16(a),1597},2,0,1,1};
            Air original=m;
            int plan[11]{},sign=(rand()%2?1:-1);
            bool keep=true;
            total++;
            for(int i=1;i<=11;i++){
                int d=16384+sign*(int(rand()%8193));
                if(n%16==0)d=16384;
                plan[i-1]=d;
                int r=m.test(d);
                if(r!=1){stops[i][-r]++;keep=false;break;}
                int y=s16(m.m.a+23725)-23725;
                auto [L,H]=costs.speed(y,y,32-i);
                if(m.m.s<L||m.m.s>H){stops[i][0]++;keep=false;break;}
            }
            if(keep){
                if(!ok++) {
                    #pragma omp critical
                    {
                        printf("survived from");original.m.print();printf(" plan");for(int x:plan)printf(" %d",x);
                        printf(" last");m.m.print();puts("");
                    }
                }
            }
        }
    }
    printf("tries %d survived %d\n",total,ok);
    for(int i=1;i<=11;i++){
        printf("update %d",i);for(int v:stops[i])printf(" %d",v);puts("");
    }
}
#endif
