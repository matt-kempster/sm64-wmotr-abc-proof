// Starting from all permissive edge exits, propagate forward to the
// start of the final six freefall movements. No camera or setup assumed.
#define T11_FALL_LIBRARY
#include "t11_fall.cpp"
#define T11_FORWARD_LIBRARY
#include "t11_free_forward.cpp"
namespace forwardBand {
using namespace forward7;
using Key=tuple<int,int,int>;
using Rows=map<Key,vector<Step>>;
Rows loadRows(const char* path){
    ifstream in(path);string line;assert(getline(in,line));Rows v;
    while(getline(in,line)){
        Step p=none;int n,q,d,id;
        int k=sscanf(line.c_str(),"%d,%d,%d,%d,%f,%f,%f,%f,%f,%f",&n,&q,&d,&id,
            &p.x.l,&p.x.h,&p.y.l,&p.y.h,&p.z.l,&p.z.h);
        assert(k==10&&valid(p)&&8<=n&&n<=25&&1<=q&&q<=4&&(d==0||d==14));
        v[{n,q,d}].push_back(p);
    }
    return v;
}
double price(Step a){return 2.*a.x.l-a.z.h;}
double gap(Step a,Step b){return max({0.,double(a.x.l)-b.x.h,double(b.x.l)-a.x.h,double(a.y.l)-b.y.h,double(b.y.l)-a.y.h,double(a.z.l)-b.z.h,double(b.z.l)-a.z.h});}
struct Summary{double dist=1e20;int rem=0;Step common=none;};
Summary go(int n,const vector<Step>&post,const vector<Step>&goal){
    Boxes v;
    for(auto p:post)add(v,p);
    for(int j=1;j<=n-6;j++){
        auto d=fall1033::motion(n-j);
        forward(v,60,50);forward(v,30,24);
        for(int k=0;k<4;k++){
            for(auto &[key,p]:v){
                p.x=p.x+d.x;
                p.z=p.z+d.z;
                p.y=p.y+max(-18.75f,1.f-j);
            }
            forward(v,150,50);forward(v,30,50);
        }
    }
    Summary s;
    for(auto &[key,p]:v)for(auto t:goal){
        s.dist=min(s.dist,gap(p,t));
        if(valid(cut(p,t))){s.rem++;unite(s.common,cut(p,t));}
    }
    return s;
}
void analyze(const char *post,const char *target){
    setup();alt::indexBlocks();
    auto p=loadRows(post),g=loadRows(target);
    assert(g.size()==134);
    // The 1033 suffix uses the landing alignment of FreeRail. The upper
    // wall bound and floor projections only need the last 32 movements.
    for(float r:{50.f,24.f})Barrier{r,10126}.check(-2115,700);
    for(int r=6;r<32;r++){
        auto d=fall1033::motion(r);
        assert(d.z.l-2.*d.x.h>139);
    }
    int cutcases=0,checked=0,open=0;
    puts("n,q,depth,test,required P,minimum gap,overlap pairs,overlap hull");
    for(auto &[key,v]:g){
        auto [n,q,d]=key;
        double low=1e20;
        for(auto a:v)low=min(low,price(a));
        printf("%d,%d,%d,",n,q,d);
        if(n>=16){
            for(auto a:v)assert(a.y.l>=-2145&&price(a)>10126);
            printf("barrier,%.6f\n",low);cutcases++;continue;
        }
        // No earlier floor, angle or ledge rejection in this pass. Re-run a
        // finer grid only when the coarse pass leaves an overlap.
        W=16;
        auto s=go(n,p.at(key),v);
        if(s.rem){W=4;s=go(n,p.at(key),v);}
        printf("%s,%.6f,%.6f,%d",s.rem?"open":"gap",low,s.dist,s.rem);
        if(s.rem)s.common.show();
        puts("");fflush(stdout);
        checked++;if(s.rem)open++;
    }
    assert(cutcases==80&&checked==54&&open==9);
    printf("cut %d, spatial %d, open %d\n",cutcases,checked,open);
}
}
#ifndef T11_FORWARD_BAND_LIBRARY
int main(int argc,char**argv){assert(argc==3);forwardBand::analyze(argv[1],argv[2]);}
#endif
