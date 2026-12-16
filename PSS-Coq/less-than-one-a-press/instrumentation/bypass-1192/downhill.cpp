// Controller starts and a separate supplied rear-wall grid. Follow only
// the ground deceleration model. Keep crossing measurements free of pushes.
#include "../late-1042/search/motion.h"

struct Probe {
    bool outer=false, pair=false, pushed=false;
    void step(int,float,float,float,int,float,float) { outer=false; }
    void touch(int q,float r,int w,float,float,float) {
        if(q && r==50 && outer && w==1034) pair=true;
        outer=q && r==50 && w==903;
        pushed=true;
    }
};

struct Stats {
    int starts=0, splits=0, pairs=0, count=0;
    double best=-1e9, worst=1e9;
    int example=0;
    M reset{},last{},before{},after{};
    void sample(M m,int id) {
        ++starts;
        int a=0,b=0,c=0;
        M initial=m,turn{};
        for(int j=1;j<=115 && abs(m.s)>278;j++) {
            Probe obs;
            M prev=m;
            int w=frame(m,obs);
            if(obs.pair) ++pairs;
            if(w<0) break;
            if(w>0) {
                a=b; b=c; c=w; turn=m;
                if(a==1192 && b==1037 && c==1188) ++splits;
                continue;
            }
            if(a==1192 && b==1038 && c==1190 && !obs.pushed &&
               prev.x>=993 && m.x<993 && m.z>prev.z) {
                double z=prev.z+(993.-prev.x)*(m.z-prev.z)/(m.x-prev.x);
                ++count;
                worst=min(worst,z);
                if(z>best) {
                    best=z; example=id; reset=initial; last=turn; before=prev; after=m;
                }
            }
        }
    }
    void print() const {
        printf("starts %d pairs %d turns-1037-1188 %d crossings-1038-1190 %d\n",
               starts,pairs,splits,count);
        if(!count) return;
        printf("Z %.9f to %.9f best ID %d\n",worst,best,example);
        for(auto m:{reset,last,before,after}) { m.print(); puts(""); }
    }
};

int main(int argc,char **argv) {
    init();
    Stats result;
    if(argc==2 && string(argv[1])=="--rear") {
        // Sweep X and magnitude immediately before yaw-zero movement.
        // Model the first step as an extra unit loss from the same start.
        for(int i=0;i<1164;i++)
            for(int j=0;j<928;j++)
                result.sample(M{-6912.f+i,-4587,6475,-365.f-.02f*j-1,0,1795},i*928+j);
    } else if(argc==1) {
        int id,x,y,u,v,a,b;
        M m;
        while(cin>>id>>x>>y>>u>>v>>a>>b>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)
            result.sample(m,id);
        if(!cin.eof() || !result.starts) return 1;
    } else return 2;
    result.print();
}
