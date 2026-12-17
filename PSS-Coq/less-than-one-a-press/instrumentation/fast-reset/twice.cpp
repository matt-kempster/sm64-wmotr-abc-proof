// Test which exact controller positions could support two changes
// of direction. Supplying yaw is a comparison, never a controller input.
#include "../late-1042/search/motion.h"
struct Q {
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int i,float,float,float){
        if(prev==903&&q&&r==50&&(i==1034||i==1038))pair=i;
        prev=q&&r==50?i:0;
    }
};
bool finish(M m,int h){
    m.a=h;
    if(frame(m)||frame(m)||frame(m)!=1189)return false;
    if(frame(m)||frame(m)||frame(m))return false;
    Q q;return frame(m,q)==-1&&q.pair==1034&&m.x>=919;
}
int main(int argc,char**argv){
    init();assert(argc==2);
    ifstream in(argv[1]);assert(in);
    int id;M m;
    long rows=0,aimed=0,near=0,ok=0;
    double best=1e9;
    while(in>>id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        int w=0;
        for(int i=3608;i<=3661;++i){w=frame(m);if(w<0)break;}
        if(w!=1201||m.s<329.3f)continue;
        rows++;
        for(int h=20160;h<=21184;h+=2){
            M b=m;b.a=h;
            bool hit=false;
            for(int k=3662;k<=3675;k++){
                w=frame(b);
                if(w==1191||w==1192)hit=true;
                else if(w)break;
            }
            if(w||!hit||b.s>=0)continue;
            aimed++;
            double d=hypot(b.x-1353.2864990234375,b.z+5177.03857421875);
            if(d>16)continue;
            near++;
            if(d<best){
                best=d;printf("close %d %d %.6f",id,h,d);m.print();b.print();puts("");
            }
            // Within each 16-unit bin, the two endpoints include both
            // possible reflected table indices for even and odd angles.
            for(int t=-7808;t<=-7424;t+=16)for(int a:{t,t+14,t+15}){
                if(finish(b,a)){
                    printf("hit %d %d %d",id,h,a);m.print();b.print();puts("");ok++;
                }
            }
        }
    }
    printf("rows %ld aimed %ld near %ld ok %ld\n",rows,aimed,near,ok);
}
