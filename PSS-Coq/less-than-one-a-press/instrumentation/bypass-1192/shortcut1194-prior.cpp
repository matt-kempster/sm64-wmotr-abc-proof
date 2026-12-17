#include "../late-1042/search/motion.h"
struct Hit {
    int w=0,pair=0;
    void step(int,float,float,float,int,float,float){w=0;}
    void touch(int q,float r,int h,float,float,float){
        if(q&&r==50&&w==903&&(h==1034||h==1038))pair=h;
        w=q&&r==50?h:0;
    }
};
struct Summary {
    int trials=0,inner=0,outer=0,pairs=0;
    void test(float x,float sp,int a){
        const auto &p=ts[1194];
        float z=(50-p.o-p.x*x)/p.z,y;
        int fl=floorAt(x,-2100,z,y);if(!fl)return;
        M orig{x,y,z,sp,a,fl},m=orig;
        trials++;
        for(int k=0;k<2;k++)if(frame(m))return;
        if(frame(m)!=1038)return;
        M aa=m;inner++;
        for(int k=0;k<2;k++)if(frame(m))return;
        if(frame(m)!=1190)return;
        M bb=m;outer++;
        for(int j=0;j<3;j++){Hit t;int w=frame(m,t);
            if(t.pair&&w==-1){
                pairs++;
                if(pairs<=15 || pairs%100==0){
                    printf("hit");orig.print();aa.print();bb.print();m.print();puts("");
                }
            }
            if(w)break;
        }
    }
};
int main(){
    init();
    Summary S;
    // On 1038 the signed facing becomes -10424-a. On 1190 it
    // becomes a-11226. The direction bins change at residues 9
    // and 10. Include residue 15 as an additional comparison.
    for(int i=350*16;i<=375*16;i++)
        for(int j=0;j<=800;j+=16)for(int b:{0,9,10,15})
            for(int u=0;u<=120;u++)
                S.test(993-(i/16.f*3)*sn(j+b)-u*.5f,i/16.f,j+b);
    cout<<"probes "<<S.trials<<" "<<S.inner<<" "<<S.outer<<" "<<S.pairs<<endl;
    int hits=0;
    auto &plane=ts[1038];
    for(int i=359*64;i<=362*64;i++)
        for(int a=-10912;a<=-10656;a+=16)
            for(int u=1024*32;u<=1041*32;u++){
                float x=u/32.f,z=(50-plane.o-plane.x*x)/plane.z,y;
                int f=floorAt(x,-2180,z,y);
                M m{x,y,z,-i/64.f,a,f},o=m;
                int j=0;
                for(;j<2;j++)if(frame(m))break;
                if(j<2 || frame(m)!=1190)continue;
                M bb=m;
                for(j=0;j<3;j++){Hit t;int w=frame(m,t);
                    if(t.pair && w==-1){
                        if(hits++<10){printf("even");o.print();bb.print();m.print();puts("");}
                    }
                    if(w)break;
                }
            }
    cout<<"even "<<hits<<endl;
}
