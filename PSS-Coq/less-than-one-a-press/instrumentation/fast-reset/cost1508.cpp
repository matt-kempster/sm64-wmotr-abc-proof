// Local speed and facing comparisons on the side route. Geometry only.
#include "../late-1042/search/motion.h"


struct Pair {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float) {
        if(q && r==50 && prev && (id==1034 || id==1038)) pair=true;
        prev=q && r==50 && id==903;
    }
};


void test(bool before, bool actual) {
    int count=0, anyPair=0, air=0;
    double lowest=1000.;
    int lowYaw=0;
    M best{},bestExit{};
    for(int i=0;i<=(actual?0:6400);i++) {
        float speed=actual?292.3768615722656f:(280.f+i/128.f);
        for(int a=actual?-32768:(before?-8000:-14600);a<=(actual?32767:(before?-6900:-13900));++a) {
            M m=before? M{1851.2401123046875f,0,-5665.54296875f,-speed-1,a,1508}:
                        M{1899.4344482421875f,0,-5801.99560546875f,speed,a,1507};
            int fl=floorAt(m.x,-2100,m.z,m.y);
            assert(fl==m.f);
            ++count;
            if(before && frame(m)<0)continue;
            M out=m;
            for(int j=1;j<=7;j++) {
                Pair obs;
                int w=frame(m,obs);
                if(obs.pair) {
                    ++anyPair;
                    if(w==-1 && m.x>=919 && m.s>0) {
                        ++air;
                        if(speed<lowest){lowest=speed;lowYaw=a;best=m;bestExit=out;}
                    }
                    break;
                }
                if(w<0)break;
            }
        }
    }
    printf("before %d actual %d trials %d pair %d candidates %d",before,actual,count,anyPair,air);
    if(air) {
        printf(" lowest exit magnitude %.8f facing %d",lowest,lowYaw);
        bestExit.print();best.print();
    }
    puts("");fflush(stdout);
}
int main(){
    init();
    test(false,true);test(true,true);
    test(false,false);test(true,false);
}
