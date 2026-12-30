// Conditional earlier entry. Vary the support and initial aligned heading
// ON 1597. Do not change either value later. The JP replay, not this
// ideal stick grid, determines whether a sequence is usable.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"
#include <random>
int main(int argc,char**argv){
    init();indexCeilings();
    mt19937 gen(15911597);
    // A descending butt slide above the same road. Keep the original
    // +27200 heading, +320.110046 speed and an unused bounce. Explore
    // a change to the first position instead of supplying the extra yaw.
    bool air=argc>2;
    int minshift=100000,small=100000;
    int best=1000000000,low=100000,far=-1,exact=0;
    int total=0,launched=0,bounced=0,landed=0,success=0;
    for(int i=0;i<(argc>1?atoi(argv[1]):1000000);i++){
        int dir[4]={int(gen()%13000+1000)&~15,int(gen()%16000+1024)&~15,
            int(gen()%16000+1024)&~15,int(gen()%7000+9500)&~15};
        int z=5280+gen()%360;
        float x0=4860.f+(5748-z)*331.f/533.f;
        float x=int(x0)+gen()%96+.5f;
        Entry e{}; if(!startPoint(1597,x,z+.5f,e))continue;
        int head=27900+gen()%2900;
        e.input.s=320.110046f;e.input.a=head;
        M incoming{},bounce{};
        int d1=0,d2=0;
        if(air){
            int zi=5743-(gen()%2?0:int(gen()%130));
            float xi=4868.5f+int(gen()%130);
            if(!startPoint(1597,xi,zi+.5f,e))continue;
            incoming=e.input;
            incoming.y+=float(1+gen()%50);
            incoming.s=320.110046f;incoming.a=27200;
            Air a{incoming};a.vy=-4.f;a.t=1;
            d1=int(gen()%8000+12000)&~15;
            d2=int(gen()%8000+12000)&~15;
            if(a.test(d1)!=2||a.m.f!=1597)continue;
            bounce=a.m;
            if(a.test(d2)!=-3||a.m.f!=1597)continue;
            if(!startPoint(1597,a.m.x,a.m.z,e))continue;
            e.input=a.m;head=a.m.a;
        }
        auto mv=slide303(e.input,dir[0],1);
        Contacts c;Exit launch;
        total++;
        if(!roll(e,mv,c,launch)||launch.end.f!=1652||c.size)continue;
        launched++;
        Air flight{launch.end};
        if(flight.test(dir[1])!=2||flight.m.f!=1591)continue;
        M first=flight.m;
        bounced++;
        if(flight.test(dir[2])!=-3||flight.m.f!=1591||flight.m.s<300)continue;
        M last=flight.m;landed++;
        Entry g{};if(!startPoint(1591,last.x,last.z,g))continue;
        g.input=last;
        auto m=slide303(last,dir[3],1);
        Exit r;
        if(m.s<300||!roll(g,m,c,r)||r.end.f!=1652||c.size)continue;
        success++;
        Air tail{r.end};
        int stay=0;
        for(;stay<15;stay++){
            int a=tail.test(15552);
            if(a!=1&&a!=2)break;
        }
        int score=abs(last.a-29456)*10000+int(hypotf(last.x-5193.5376f,last.z-5208.28125f)*10);
        if(last.a==29456)exact++;
        int shift=int(hypotf(incoming.x-4868.5f,incoming.z-5743.5f)*10);
        int height=int(incoming.y-ts[1597].floor(incoming.x,incoming.z));
        if(score<best||head<low||stay>far||(air&&(shift<minshift||height<small))){
            if(air){
                minshift=min(minshift,shift);small=min(small,height);
                printf("air %d %d shift %d h %d",d1,d2,shift,height);
                incoming.print();bounce.print();puts("");
            }
            best=min(best,score);low=min(low,head);far=max(far,stay);
            printf("score %d stay %d sticks %d %d %d %d",score,stay,dir[0],dir[1],dir[2],dir[3]);
            for(auto p:{e.input,launch.end,first,last,r.end})p.print();
            puts("");fflush(stdout);
        }
    }
    printf("%d starts %d launches %d bounces %d landings %d successes %d exact\n",total,launched,bounced,landed,success,exact);
}
