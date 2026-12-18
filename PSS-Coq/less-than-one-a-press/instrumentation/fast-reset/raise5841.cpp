// Can more speed *before* 770 replace the late increase? Supplied states
// on 3618, plus one supplied facing after 1191. No late speed change.
#include "pair1198.h"
struct Trial {
    int n=0,w=0,drop=0;
    M best{},turn{},start{},end{},first{};
    int dt=0,delay=0;
    void add(M p) {
        ++n;
        M m=p,entry{};
        for(int j=1;j<=68;j++){
            int wall=frame(m);
            if(j==1){
                if(wall!=770)return;
                entry=m;
            }
            if(wall<0||abs(m.s)<310.9f)return;
            if(wall!=1191)continue;
            if(m.s>=0)return;
            ++w;
            M origin=m;
            for(int k=0;k<=5;k++) {
                if(k&&frame(m))break;
                if(m.f!=1508||m.s>-310.9f)continue;
                for(int a=-7680;a<=-7104;a+=16){
                    M r=m;r.a=a;
                    if(frame(r)!=1189)continue;
                    bool coast=true;
                    for(int i=1;i<=3;i++)if(frame(r)){coast=false;break;}
                    if(!coast)continue;
                    Pair obs;
                    if(frame(r,obs)==-1&&obs.pair&&r.x>=919&&r.s>0){
                        if(!drop||p.s>best.s){
                            best=p;first=entry;turn=origin;start=m;start.a=a;end=r;dt=j;delay=k;
                        }
                        ++drop;return;
                    }
                }
            }
            return;
        }
    }
    void show(){
        printf("tests %d 1191 %d drop %d\n",n,w,drop);
        if(drop){
            printf(" best");best.print();printf(" 770");first.print();
            printf(" 1191@%d",3618+dt);turn.print();printf(" supply@%d",3618+dt+delay);start.print();
            printf(" drop");end.print();puts("");
        }
        fflush(stdout);
    }
};
int main(){
    init();
    for(int grid:{0,1}){
        for(int mode=0;mode<3;mode++){
            Trial test;
            int by=(grid&&mode==2)?8:1;
            for(int speed=(grid?365:358)*32;speed<=380*32;speed+=by){
                M p{-5939.36962890625f,0,2722.1259765625f,-speed/32.f,-5841,0};
                if(mode==1)p.x=-6038.42041015625f,p.z=2352.6748046875f;
                auto at_z=[&](){
                    p.f=floorAt(p.x,-4100,p.z,p.y);
                    assert(p.f);
                    if(!grid)test.add(p);
                    else if(mode<2)for(int a=-6208;a<=-5376;a+=2){p.a=a;test.add(p);}
                    else for(int a=-5936;a<=-5536;a+=8){p.a=a;test.add(p);}
                };
                if(mode<2)at_z();
                else for(int z=2200;z<=2900;z+=grid?4:1){
                    p.z=z;
                    at_z();
                }
            }
            printf("grid %d mode %d ",grid,mode);test.show();
        }
    }
}
