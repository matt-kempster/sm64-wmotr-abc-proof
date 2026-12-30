// Reconstruct the two alternative releases from an exact supplied
// grounded origin, then try varying the early steering of the new air leg.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"
#include "first_slide.h"
void tryExit(M start,int initial,int bounce,int d,int split,int e,int f,int target){
    Entry p{};assert(startPoint(start.f,start.x,start.z,p));
    p.input.s=start.s;p.input.a=start.a;
    auto v=slide303(p.input,0,1);
    Contacts c{};Exit r{};assert(roll(p,v,c,r));
    printf("launch");p.input.print();printf(" Q%d",r.q);r.end.print();puts("");
    Air a{r.end};
    for(int t=1;t<=60;t++){
        auto [x,y,z,s,b,h]=a.m;float g;
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);h=floorAt(x,y,z,g);assert(h);
        int u=a.test(t<=bounce?initial:t<=split?d:t<=30?e:f);
        if(t==bounce){assert(u==2);printf("bounce %d",t);a.m.print();puts("");continue;}
        if(t>=31)printf("poll %d %.9g %.9g %.9g f%d gap%.9g\n",t,x,y,z,h,y-g);
        if(u==1)continue;
        assert(u==-3&&a.m.f==target);printf("land %d",t);a.m.print();puts("");
        break;
    }
    p=Entry{};p.input=a.m;p.x=a.m.x;p.z=a.m.z;
    wall(p.x,p.input.y+60,p.z,50,0,p.prior);wall(p.x,p.input.y+30,p.z,24,0,p.prior);
    float h;p.input.f=floorAt(p.x,p.input.y,p.z,h);assert(p.input.f);
    p.input.x=p.x;p.input.z=p.z;
    int launched=0,kept=0,pass=0,air=0,ground=0,other=0;
    float bestZ=-1e9;
    for(int heading=0;heading<65536;heading+=1024){
        auto move=slide303(p.input,heading,1.f);
        if(!roll(p,move,c,r))continue;
        ++launched;
        if(heading==16384){
            printf("ground");p.input.print();printf(" Q%d hits%s",r.q,c.list(true).c_str());r.end.print();puts("");
        }
        if(r.end.s<288.390625f)continue;
        ++kept;
        for(int g=-32768;g<32768;g+=2048)
        for(int cut:{5,10,15,20,25})
        for(int last=-32768;last<32768;last+=2048){
            Air q{r.end};bool finished=false;
            for(int i=1;i<=31;i++){
                int out=q.test(i<=cut?g:last);
                if(out==1||out==2){if(i==31)pass++;continue;}
                if(out==3){air++;bestZ=max(q.m.z,bestZ);}
                else if(out==-3)ground++;
                else other++;
                finished=true;break;
            }
            if(!finished)assert(q.t==31);
        }
    }
    printf("ground options %d high %d schedules %d pass31 %d switch %d land %d interrupted %d bestZtransfer %.9g\n",launched,kept,kept*32*5*32,pass,air,ground,other,bestZ);
}
int main(){
    init();indexCeilings();
    tryExit({5136.39404f,0,5484.53027f,376,30464,1597},-16384,1,22528,20,0,15360,1170);
    tryExit({2293.54541f,0,4735.09082f,310,-31744,1552},16384,7,-7552,28,3072,0,1507);
}
