// At each completed sample, replace facing just once. Do not assume a
// particular return wall. The first facing change at 3629 is also supplied.
#include "../late-1042/search/motion.h"

struct Pair {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float) {
        if(q && r==50 && prev && (id==1034 || id==1038)) pair=true;
        prev=q && r==50 && id==903;
    }
};

void scan(int h, bool reverse) {
    M start{-5895,-4053.18505859375f,-1575.138916015625f,-361.78070068359375f,h,1410};
    int trials=0, success=0;
    for (int t=3629;t<3684;++t) {
        if(t>=3650) {
            int count=0, pair=0, drops=0, best=65536, yaw=0, when=0;
            M launch{};
            for(int a=-32768;a<=32767;++a) {
                ++trials;
                M m=start;
                m.a=a;
                if(reverse)m.s=-m.s;
                for(int n=t+1;n<=3684;++n){
                    Pair hits;
                    int w=frame(m,hits);
                    if(hits.pair) {
                        ++pair;
                        if(w==-1) {
                            ++drops;
                            if(m.s>0 && m.x>=919) {
                                ++count;
                                int d=abs(int(s16(a-start.a+(reverse?32768:0))));
                                if(d<best){best=d; yaw=a; when=n; launch=m;}
                            }
                        }
                        break;
                    }
                    if(w<0)break;
                }
            }
            if(pair) {
                printf("early %d reverse %d after %d",h,reverse,t);start.print();
                printf(" pairs %d drops %d filtered %d",pair,drops,count);
                if(count){
                    printf(" min motion delta %d yaw %d at %d",best,yaw,when);
                    launch.print();
                }
                puts("");fflush(stdout);
            }
            if(!reverse && t==3674 && h>=1129)assert(count==15);
            success+=count;
        }
        if(frame(start)<0)break;
    }
    printf("early %d reverse %d tried %d filtered %d\n",h,reverse,trials,success);
    fflush(stdout);
}

int main(int argc,char** argv) {
    init();
    for(int h=1130;h>=(argc==1?1130:1120);--h) {
        scan(h,false);
        scan(h,true);
    }
}
