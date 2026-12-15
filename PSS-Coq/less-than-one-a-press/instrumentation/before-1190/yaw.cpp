// Do the actual high-speed negative arrivals already have usable positions?
// Only yaw is supplied. First require a positive turn on 1190 or 1189.
// Ground-only search to the first exit, for six further updates.
#include "../late-1042/search/air.h"
struct Turn{
    bool contact=false,seen=false,pair=false;
    void step(int,float,float,float,int,float,float){seen=false;}
    void touch(int q,float r,int w,float,float,float){
        contact |= w==1190;
        if(q && r==50 && seen && w==1034)pair=true;
        seen=q && r==50 && w==903;
    }
};
int main(){
    init();
    int id,n,w;
    float cap,d;
    M m;
    vector<M> starts;
    set<tuple<float,float,float,float,int>> seen;
    while(cin>>id>>n>>w>>cap>>d>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        if(m.s<=-314.6961669921875f && d<=400 && n<3690 &&
           seen.emplace(m.x,m.y,m.z,m.s,m.f).second)starts.push_back(m);
    }
    long all=0,hit=0,air=0,both=0;
    #pragma omp parallel for reduction(+:all,hit,air,both) schedule(dynamic)
    for(size_t i=0;i<starts.size();i++)for(int a=-32768;a<32768;a++){
        M p=starts[i];p.a=a;
        Turn t;
        int j=frame(p,t);
        if(j!=1190 && j!=1189)continue;
        ++all;
        if(t.contact)++hit;
        for(int k=1;k<=6;k++){
            Turn u;
            int w=frame(p,u);
            if(w==-1){
                ++air;
                if(u.pair){
                    ++both;
                    #pragma omp critical
                    {printf("pair %d %d",a,k);starts[i].print();p.print();puts("");}
                }
            }
            if(w<0)break;
        }
    }
    printf("%zu starts %ld turns %ld touch 1190 %ld air %ld pair\n",starts.size(),all,hit,air,both);
}
