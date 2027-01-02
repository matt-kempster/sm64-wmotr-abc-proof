// A second forward check. Begin at every coarse post-ground exit,
// ignore the reverse flight, and never require an airborne interruption.
#define T11_FORWARD_BAND_LIBRARY
#include "t11_forward_band.cpp"

namespace forwardBand {
Summary direct(int n,int q,int depth,const V& post){
    Boxes v;
    for(auto a:post)add(v,a);
    for(int j=1;j<=n;j++){
        auto d=fall1033::motion(n-j);
        forward(v,60,50);forward(v,30,24);
        for(int k=1;k<=(j==n?q:4);k++){
            for(auto &[key,p]:v){
                p.x=p.x+d.x;
                p.y=p.y+max(-18.75f,1.f-j);
                p.z=p.z+d.z;
            }
            // Retain even a landing, a bonk or a successful grab as if
            // Mario could keep falling with unchanged facing and velocity.
            forward(v,150,50);forward(v,30,50);
        }
    }
    auto t=fall1033::goal.goal;
    t.y=t.y-fall1033::depths[depth!=0];
    Summary s;assert(!v.empty());
    for(auto &[key,p]:v){
        s.dist=min(s.dist,gap(p,t));
        if(valid(cut(p,t))){s.rem++;unite(s.common,cut(p,t));}
    }
    return s;
}
void check(string folder){
    setup();
    auto post=loadRows((folder+"/post.csv").c_str());
    auto reverse=loadRows((folder+"/t11-departures.csv").c_str());
    int checked=0,shared=0,open=0;
    puts("n,q,depth,also in reverse,width,minimum gap,overlaps");
    for(auto &[key,v]:post){
        auto [n,q,d]=key;
        if(n>=16)continue;
        bool shares=false;
        for(auto a:v)for(auto b:reverse[key])if(valid(cut(a,b)))shares=true;
        W=16;auto s=direct(n,q,d,v);
        if(s.rem){W=4;s=direct(n,q,d,v);}
        printf("%d,%d,%d,%d,%d,%.6f,%d",n,q,d,int(shares),W,s.dist,s.rem);
        if(s.rem)s.common.show();
        puts("");fflush(stdout);
        ++checked;shared+=shares;open+=s.rem>0;
    }
    printf("direct checks %d, including %d with reverse overlap, open %d\n",checked,shared,open);
    assert(checked==54&&shared==7&&open==0);
}
}
int main(int argc,char**argv){assert(argc==2);forwardBand::check(argv[1]);}
