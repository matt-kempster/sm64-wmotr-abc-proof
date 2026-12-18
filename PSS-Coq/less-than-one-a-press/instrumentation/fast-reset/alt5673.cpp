// Ground-only comparison of exact-angle 1001 arrivals. See alt5673.md.
#include "pair1198.h"

constexpr int order[]={770,779,770,1130,1139,1001,1198,1191};
constexpr int fast[]={1,6,11,16,23,35,45,53};

bool exact_order(M m,int &five,int &timed){
    int k=0;
    bool correct=true;
    for(int j=1;j<=65;j++){
        int w=frame(m);
        if(!w)continue;
        if(w!=order[k]||(!k&&j!=1))break;
        correct&=j==fast[k];
        if(k==2&&correct)five++;
        if(++k==8){
            timed+=correct;
            return true;
        }
    }
    return false;
}

void check(M start,M late,int lateYaw){
    int five=0,timed=0,through=0,any=0,drops=0,tests=0;
    float first=0,low=0,high=0;
    for(int k=350*256;k<=376*256;k++){
        M m=start;
        m.s=-k/256.f;
        through+=exact_order(m,five,timed);
        if(!first&&five)first=-m.s;
    }
    printf("at 3618");start.print();
    printf(" order %d timed %d both crossings %d from %.9g\n",through,timed,five,first);

    for(int a=-32768;a<=32767;a++){
        M m=late;
        m.a=a;
        for(int j=1;j<=6;j++){
            Pair p;
            int w=frame(m,p);
            if(p.pair){any++;break;}
            if(w<0)break;
        }
    }
    for(int k=306*32768;k<=321*32768;k++){
        M m=late;
        m.s=-k/32768.f;
        m.a=lateYaw;
        tests++;
        if(frame(m)!=1189||frame(m)||frame(m)||frame(m))continue;
        Pair p;
        if(frame(m,p)==-1&&p.pair&&m.s>0&&m.x>=919){
            if(!drops)low=k/32768.f;
            high=k/32768.f;
            drops++;
        }
    }
    printf("at 3678");late.print();
    printf(" pairs at actual speed %d. At %d, %d of %d drops from %.9g to %.9g\n",
           any,lateYaw,drops,tests,low,high);
    assert(any==0&&drops>0);
}

int main(){
    init();
    check({-6047.86669921875f,-4471.666015625f,2853.57080078125f,-355.1895751953125f,-5673,1585},
          {1869.1436767578125f,-2256.294189453125f,-5655.5576171875f,-295.1895751953125f,-28809,1508},
          -7328);
    check({-6062.27490234375f,-4472.9892578125f,2867.64453125f,-355.44476318359375f,-5673,1585},
          {1870.82373046875f,-2256.130126953125f,-5654.09326171875f,-295.44476318359375f,-28809,1508},
          -7312);
}
