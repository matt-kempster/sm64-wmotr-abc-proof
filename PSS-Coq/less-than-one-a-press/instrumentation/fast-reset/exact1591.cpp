// Invert five ordinary air movements to the exact edge example.
// This recovers an incoming flight, not the earlier source of its height.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"
#include <random>
namespace exact {
constexpr float speed=320.110046f, finalSpeed=311.171692f;
constexpr int head=27200,target=29456;
constexpr float tx=5193.537598f,tz=5208.28125f;
int dy(int d){return int(512.f*sn(d));}
int cost(int d){return int((speed-.35f+1.5f*cs(d)-1.f-speed)*32768.f);}
void search(int n){
    // All speeds are within a single binary32 exponent. Keep only
    // solutions with exact accumulated velocity and heading increments.
    using Pair=pair<int,int>;
    map<Pair,Pair> end;
    for(int i=5120;i<27904;i+=16)for(int j=i;j<27904;j+=16)
        end[{dy(i)+dy(j),cost(i)+cost(j)}]={i,j};
    mt19937 gen(1597);
    int count=0,valid=0;
    for(int trial=0;trial<n;trial++){
        int need=target-head,units=int((finalSpeed-speed)*32768.f);
        int d[5]={};
        for(int i=0;i<3;i++){
            d[i]=int(7200+gen()%18800)&~15;
            need-=dy(d[i]);units-=cost(d[i]);
        }
        auto it=end.find({need,units});if(it==end.end())continue;
        tie(d[3],d[4])=it->second;
        float v=speed,dx[5],dz[5];int a=head;
        for(int j=0;j<5;j++){
            v-=.35f;v+=1.5f*cs(d[j]);v-=1.f;a+=dy(d[j]);
            dx[j]=v*sn(a)*.25f;dz[j]=v*cs(a)*.25f;
        }
        // Half-ulp ties can depend on the current speed's low bit.
        if(v!=finalSpeed||a!=target)continue;
        count++;
        float x=tx,z=tz;
        for(int j=4;j>=0;j--)for(int q=0;q<(j>=3?1:4);q++){x-=dx[j];z-=dz[j];}
        float h;int f=floorAt(x,-230.f,z,h);
        M first{x,-230.f,z,speed,head,f};
        if(!f||h>=first.y)continue;
        Air b{first};b.t=1;b.vy=-4;
        if(b.test(d[0])!=1||b.test(d[1])!=1||b.test(d[2])!=1||
           b.test(d[3])!=2||b.m.f!=1597||b.test(d[4])!=-3)continue;
        auto m=b.m;
        if(m.f!=1591||m.a!=target||m.s!=finalSpeed||m.x!=tx||m.z!=tz)continue;
        Entry e{};if(!startPoint(m.f,m.x,m.z,e))continue;
        e.input=m;Contacts c;Exit r;
        if(!roll(e,slide303(m,16384,1),c,r)||r.end.s<300)continue;
        assert(4600<=x&&x<4800&&6100<=z&&z<6300); // Checked in source1591.cpp
        if(valid++<128){
            printf("start");first.print();printf(" floorHeight %.9g dirs",h);
            for(int i:d)printf(" %d",i);
            printf(" end");r.end.print();puts("");
        }
    }
    printf("%d plans, %d exact changes, %d exact arrivals with relaunch\n",n,count,valid);
    assert(valid==6179);
}
}
int main(){init();indexCeilings();exact::search(800000);}
