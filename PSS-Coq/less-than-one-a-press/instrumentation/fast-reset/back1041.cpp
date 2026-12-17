#include "../late-1042/search/motion.h"
struct Obs{
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(prev==903&&q&&r==50&&(w==1034||w==1038))pair=w;
        prev=q&&r==50?w:0;
    }
};
M wallstart(int w,float z,float speed,int yaw){
    auto t=ts[w];float x=(50.f-t.o-t.z*z)/t.x,y=0;
    int f=floorAt(x,-1800,z,y);
    return {x,y,z,speed,yaw,f};
}
int flip(int w,int a){return s16(2*ts[w].ang-a);}

struct R {
    int n=0,t=0,n41=0,n45=0,out=0,pairs=0,ok=0;
    M best{};
    void test(M start,int w0,bool trace=false){
        n++; M m=start;int t0=w0?1:0;
        for(int k=1;k<=t0+10;++k){
            Obs o;int w=frame(m,o);
            if(trace){printf("step %d wall %d pair %d",k,w,o.pair);m.print();puts("");}
            if(w0&&k==1){
                if(w!=w0 && !(w0==1187 && w==1188) && !(w0==1186 && w==1185))return;
                t++;
            }else if(k==t0+3){
                if(w==1041)n41++;
                else if(w==1045)n45++;
                else return;
            }else if(k==t0+6){
                if(w!=1189&&w!=1190)return;
                out++;
            }else if(w||o.pair){
                if(o.pair){
                    pairs++;
                    if(m.x>=919&&w==-1){
                        ok++;
                        if(!best.s||abs(m.s-308.69)<.01)best=start;
                    }
                }
                return;
            }
        }
    }
};
M prepare(int wall,float x,float z,float v,int h){
    float y=0;
    int f=floorAt(x,-1800,z,y);
    int b=flip(1041,flip(1189,h));
    return {x,y,z,-v-7,flip(wall,b),f};
}
int main(int argc,char**argv){
    init();
    if(argc==5){
        R r;
        int h=stoi(argv[4]);
        M start=prepare(1187,stof(argv[1]),stof(argv[2]),stof(argv[3]),h);
        start.print();puts("");
        r.test(start,1187,true);
        return 0;
    }
    for(int wall:{1187,1186}){
        for(float v:{312.692230224609375f,312.783966064453125f,312.725433349609375f,312.89599609375f,313.31494140625f}){
            for(int h=-14048;h>=-14144;h-=16){
                R r;
                for(int i=-4660*64;i<=-4490*64;i++){
                    for(float x:{1990.f,2000.f,2010.f}){
                        auto m=prepare(wall,x,i/64.f,v,h);
                        if(m.f)r.test(m,wall);
                    }
                }
                printf("w%d %.9g %d trials %d t %d 41 %d 45 %d out %d pairs %d ok %d",wall,v,h,r.n,r.t,r.n41,r.n45,r.out,r.pairs,r.ok);
                if(r.ok)r.best.print();
                puts("");fflush(stdout);
            }
        }
    }
}
