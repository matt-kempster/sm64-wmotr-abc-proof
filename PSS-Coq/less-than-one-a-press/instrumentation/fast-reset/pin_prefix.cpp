// Ground calculator extensions of the existing JP controller starts.
// The two small drop lists were checked separately in the original JP studies.
#include "return_bank.h"

struct Stats{
    int drops=0,live=0,fast=0,west=0,south=0,both=0;
    float maxSw=0,dist=1e9f;
    M closest{};
    void add(M m){
        drops++;
        if(m.y< -2024) return;
        live++;
        bool w=sn(m.a)<0,s=cs(m.a)<0;
        if(w&&s)maxSw=max(maxSw,m.s);
        if(m.s<290)return;
        fast++;west+=w;south+=s;both+=w&&s;
        float r=hypotf(m.x-2178.4287109375f,m.z+2102.978515625f);
        if(r<dist){dist=r;closest=m;}
    }
    void show(const char *label){
        printf("%s count %d y>=-2024 %d +290 %d west %d downhill %d both %d max positive SW %.9g\n",
               label,drops,live,fast,west,south,both,maxSw);
        if(fast){printf("closest XZ %.9g",dist);closest.print();puts("");}
    }
};

int main(int argc,char** argv){
    assert(argc==2);
    init();
    ifstream pads(argv[1]),history("../rory-approach/replay");
    assert(pads&&history);
    Stats check,big;
    string line;
    while(getline(pads,line)){
        string tag; int b,i,k,t;
        istringstream in(line);
        M m;in>>tag>>b>>i>>k>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
        assert(in);check.add(m);
    }
    assert(check.drops==22);
    while(getline(history,line)){
        auto p=line.find(" True drop ('freefall', ");
        if(p==string::npos)continue;
        replace(line.begin(),line.end(),',',' ');
        istringstream in(line.substr(p+string(" True drop ('freefall', ").size()));
        M m;in>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
        assert(in);check.add(m);
    }
    assert(check.drops==32);
    check.show("controller-checked lists, repeated histories allowed");
    fflush(stdout);
    auto records=readStarts();
    printf("archived starts %zu\n",records.size());
    fflush(stdout);
    for(const auto& r:records){
        M m=r.m;
        for(int t=r.t+1;t<=3795&&abs(m.s)>=240;t++){
            int step=frame(m);
            if(step<0){if(step==-1) big.add(m);break;}
        }
    }
    big.show("modeled first drops");
}
