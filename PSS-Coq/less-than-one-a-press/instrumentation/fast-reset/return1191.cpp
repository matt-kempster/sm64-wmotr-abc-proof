// Positive 1191 departures. Build and run as described in return1191.md.
#include "pair1198.h"
struct Record {
    long long n=0,pairs=0,near=0,repeat=0,aim=0,land=0,good=0;
    double error=1e8;
    M start{},last{};
    map<vector<int>,long long> turns;
    void run(M b) {
        n++;
        M m=b;
        vector<int> ws;
        for(int j=1;j<=20&&fabsf(m.s)>305;j++){
            Pair p;
            int w=frame(m,p);
            if(p.pair){
                pairs++;
                if(pairs<=8){printf("pair %d %d",j,w);b.print();m.print();printf(" turns");for(int r:ws)printf(" %d",r);puts("");}
            }
            if(w<0)break;
            if(w)ws.push_back(w);
            int h=s16(m.a + (m.s>0?32768:0));
            double d=hypot(m.x-1852.3585205078125,m.z+5645.94482421875);
            if(d<1)near++;
            if(h>=-7328&&h<=-7313){
                aim++;
                if(d<error){error=d;start=b;last=m;}
                if(w==1037&&ws.size()==3&&ws[0]==1037&&ws[1]==1190)repeat++;
            }
            if((w==1189||w==1190)&&h>=18176&&h<=18784){
                land++;
                if(m.s>0)good++;
            }
        }
        turns[ws]++;
    }
    void show(float s) {
        printf("speed %.9g rows %lld pairs %lld within1 %lld bin %lld repeat %lld exits %lld positive %lld closest %.8f",s,n,pairs,near,aim,repeat,land,good,error);
        start.print();last.print();puts("");fflush(stdout);
    }
};
int main(){
    init();
    auto &t=ts[1191];assert(t.ang==-6135);
    for(float s:{318.6427001953125f,319.6427001953125f,322.6427001953125f,325.6427001953125f,328.6427001953125f,333.6427001953125f}){
        Record r;
        for(int i=943*2;i<=1683*2;i++){
            float x=i*.5f,z=(50.f-t.o-t.x*x)/t.z;
            M m{x,-1900,z,s,0,0};
            m.f=floorAt(x,m.y,z,m.y);
            if(!m.f||m.y< -2450||m.y> -2100)continue;
            for(int a=-17056;a<=4786;a+=16) {
                m.a=a;r.run(m);
            }
            for(int a=-7438;a>=-7453;a--)if(a%16!=0){m.a=a;r.run(m);}
        }
        r.show(s);
    }
}
