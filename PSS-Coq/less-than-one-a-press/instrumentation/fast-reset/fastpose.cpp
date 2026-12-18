// Every binary32 X across the back wall at the same deceleration reset.
#include "pair1198.h"

struct Result {
    long long count = 0;
    double miss = 1e20;
    float x;
    M m;
    int t;
    void candidate(float start, M v, int time, double d) {
        count++;
        if(d<miss) miss=d, x=start, m=v, t=time;
    }
    void report(const char *key) {
        cout << key << " " << count;
        if(count) {
            printf(" closest %.9f X %.9f t%d",miss,x,t);
            m.print();
        }
        puts("");
    }
};

// Diagnostic only. Change one yaw at a time on the newly tuned JP line.
void angles() {
    map<string,Result> best;
    M base{-5898.25732421875f,-4587,6093.357421875f,-381.6427001953125f,0,1794};
    long long starts=0;
    for(int u=3608;u<=3673;++u) {
        for(int a=-32768;a<=32767;a++) {
            M m=base;
            m.a=a;
            starts++;
            int previous=0;
            for(int t=u+1;t<=3678;t++) {
                Pair obs;
                int w=frame(m,obs);
                double r=hypot(m.x-1903.3,m.z+5795.4);
                auto entry=[&](string key,double d){best[key].candidate(a,m,u,d);};
                if(obs.pair)entry("pair",r);
                if(w<0)break;
                if(w==1041&&m.s<0)entry("negative1041",hypot(m.x-1366.56,m.z+5119.65));
                if(t==3671&&w==1041&&m.s<0){
                    entry("3671-1041",hypot(m.x-1366.56,m.z+5119.65));
                    entry("3671aim",abs(int(s16(m.a+7328))));
                }
                if(t==3674&&w==1189&&m.s>0){
                    entry("3674exit",r);
                    entry("3674aim",abs(int(s16(m.a+14322))));
                    if(previous==1041){
                        entry("3674via",r);
                        entry("3674viaAim",abs(int(s16(m.a+14322))));
                    }
                }
                if(w)previous=w;
            }
        }
        assert(frame(base)>=0);
    }
    printf("single yaw starts %lld (X column is supplied yaw, t is substitution sample)\n",starts);
    for(auto entry:best)entry.second.report(entry.first.c_str());
}

int main(int argc,char **argv) {
    init();
    if(argc==2 && string(argv[1])=="--angles"){ angles(); return 0; }
    map<string,Result> results;
    long long starts=0,steps=0,early=0;
    float lo=-7586,hi=-5128;
    if(argc==3) {lo=atof(argv[1]);hi=atof(argv[2]);}
    for(int i=int(lo*2048);i<=int(hi*2048);i++) {
        float x=i/2048.f;
        M m{x,-4587,6093.357421875f,-381.6427001953125f,0,0};
        starts++;
        int previous=0;
        for(int t=3609;t<=3684;t++) {
            Pair obs;
            int w=frame(m,obs);
            steps++;
            double d=hypot(m.x-1903.3,m.z+5795.4);
            if(obs.pair) results["pair"].candidate(x,m,t,d);
            if(w<0) {if(t<=3674)early++; break;}
            if(w==1041) results["1041"].candidate(x,m,t,hypot(m.x-1366.56,m.z+5119.65));
            if(w==1189) {
                results["1189"].candidate(x,m,t,d);
                if(previous==1041) results["1041-1189"].candidate(x,m,t,d);
            }
            if(t==3671 && m.s<0) {
                results["3671-"].candidate(x,m,t,hypot(m.x-1366.56,m.z+5119.65));
                if(w==1041)results["3671-1041"].candidate(x,m,t,hypot(m.x-1366.56,m.z+5119.65));
            }
            if(t==3674 && m.s>0) {
                results["3674+"].candidate(x,m,t,d);
                if(m.a==-14322) results["3674+yaw"].candidate(x,m,t,d);
                if(w==1189) results["3674+1189"].candidate(x,m,t,d);
            }
            if(w)previous=w;
        }
    }
    printf("starts %lld steps %lld stopped_by3674 %lld\n",starts,steps,early);
    for(auto name:{"1041","1189","1041-1189","3671-","3671-1041","3674+","3674+yaw","3674+1189","pair"}) results[name].report(name);
}
