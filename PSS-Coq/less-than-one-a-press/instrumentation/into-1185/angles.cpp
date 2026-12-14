#include "../late-1042/search/motion.h"

// The verifier exports each controller checkpoint as n x y z s yaw floor.
// Count reflection events across all branches. The prior 1007/8/9 flag
// counts sign-changing turns only, not glancing contacts. Ties use first yaw.
struct Results {
    int hits = 0, pos = 0, fast = 0, proper = 0, chain = 0;
    float peak = 0, best = 0, skip = 0, peak86 = 0, best44 = 0;
    int aPeak=0,aBest=0,aSkip=0,a86=0,a44=0;
    float dist=1e6; int near=0;
    void test(M m, int yaw, int stop) {
        m.a = yaw;
        bool eight=false;
        int run=0;
        int script[]={1185,1044,1186,1041,1189};
        for (int j=1; j<=stop; j++) {
            int w = frame(m);
            if (w<0 || fabs(m.s)<240) break;
            if (w==0) continue;
            if (w==1008 || w==1009 || w==1007) eight=true;
            if (w==1186 && m.s>peak86){peak86=m.s;a86=yaw;}
            if (w==1185){
                hits++;
                if(fabs(m.s)>peak) {peak=fabs(m.s);aPeak=yaw;}
                if(m.s>0){
                    pos++;
                    if(m.s>=324.84f)fast++;
                    if(m.s>best) {best=m.s;aBest=yaw;}
                    if(!eight && m.s>skip) {skip=m.s;aSkip=yaw;}
                    float d=hypotf(m.x-2224.048828125f,m.z+4072.730224609375f);
                    if(d<dist){dist=d;near=yaw;}
                    if(abs(int(s16(m.a+19881)))<=10)proper++;
                }
            }
            if (w==1185 && m.s>0)run=1;
            else if(run && w==script[run]){
                ++run;
                if(run==2 && -m.s>best44){best44=-m.s;a44=yaw;}
                if(run==5){chain++;run=0;}
            } else run=0;
        }
    }
    void report(int i){
        printf("%d %d %d %d %d %d %.8f %d %.8f %d %.8f %d %.8f %d %.8f %d %.8f %d\n",i,hits,pos,fast,proper,chain,peak,aPeak,best,aBest,skip,aSkip,peak86,a86,best44,a44,dist,near);
        fflush(stdout);
    }
};
int main(){
    init();
    vector<pair<int,M>> starts;
    int n; M m;
    while(cin>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)starts.push_back({n,m});
    assert(starts.size()==44);
    #pragma omp parallel for schedule(dynamic) num_threads(4)
    for(int k=(int)starts.size()-1;k>=0;k--){
        auto [i,q]=starts[k];
        Results row;
        for (int yaw=-32768;yaw<32768;yaw++) row.test(q,yaw,3720-i);
        row.report(i);
    }
}
