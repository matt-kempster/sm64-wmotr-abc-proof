// After the 1597 bounce, deliberately land again on +1. Is a fresh launch possible?
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"

int main(){
    init();indexCeilings();
    int land=0,rolls=0,airborne=0,fresh=0,rc[5]{};
    float best=0;int topa=0,topb=0;
    int maxyaw=-65536, minyaw=65536, latest=0, bestA=-1, bestB=-1;
    int limits[14]{}, res[9]{};
    M restart{}, final{};
    int finalKind=0;
    M afterBounce{}, fromBounce{};int bounceA=-1,bounceB=-1;float freshSpeed=0;
    map<int,int> reboundFloor;
    map<pair<int,int>,int> events;
    int third=0;float bestThird=0;
    Exit top{};
    M via{};
    for(int d=0;d<65536;d+=16){
        Air m{{5031.962890625f,-294.47930908203125f,5474.2734375f,317.1602783203125f,26697,1597},2,0,1,1};
        if(m.test(d)!=-3)continue;
        land++;
        auto &p=m.m;
        Entry e{};
        e.x=p.x;e.z=p.z;
        wall(e.x,p.y+60,e.z,50,0,e.prior);wall(e.x,p.y+30,e.z,24,0,e.prior);
        float h;
        e.input=p;e.input.f=floorAt(e.x,p.y,e.z,h);
        assert(e.input.f&&p.y+160.f<ceiling(e.x,e.z,h));
        for(int a=0;a<65536;a+=16){
            auto motion=slide303(e.input,a,1.f);Contacts c;Exit out;
            rolls++;
            if(!roll(e,motion,c,out))continue;
            airborne++;rc[out.q]++;
            if(out.end.s>best){
                best=out.end.s;topa=d;topb=a;top=out;via=p;
            }
            if(out.end.s>=300)fresh++;
            minyaw=min(minyaw,out.end.a);maxyaw=max(maxyaw,out.end.a);
            Air test{out.end};
            int kind=1,t=0;
            while(t<12&&kind==1){kind=test.test(16384);t++;}
            limits[t]++;res[kind+4]++;
            if(kind==2){
                reboundFloor[test.m.f]++;
                if(test.m.s>freshSpeed){freshSpeed=test.m.s;bounceA=d;bounceB=a;afterBounce=test.m;fromBounce=out.end;}
                while(t<12&&(kind==1||kind==2)){kind=test.test(16384);t++;}
                events[{kind,t}]++;
                if(kind==-3){
                    auto &w=test.m;Entry start{};
                    start.x=w.x;start.z=w.z;
                    wall(start.x,w.y+60,start.z,50,0,start.prior);wall(start.x,w.y+30,start.z,24,0,start.prior);
                    start.input=w;start.input.f=floorAt(start.x,w.y,start.z,h);assert(start.input.f);
                    for(int a3=0;a3<65536;a3+=2048){
                        auto m3=slide303(start.input,a3,1.f);Contacts c3;Exit out3;
                        if(!roll(start,m3,c3,out3))continue;
                        third++;
                        if(out3.end.s>bestThird){bestThird=out3.end.s;
                            if(third==1){
                                printf("third relative %d %d %d landing",d,a,a3);w.print();
                                printf(" launch");out3.end.print();puts("");
                            }
                        }
                    }
                }
            }
            if(t>latest||(t==latest&&test.m.s>final.s)){
                latest=t;bestA=d;bestB=a;restart=out.end;final=test.m;finalKind=kind;
            }
        }
    }
    printf("land %d rolls %d air %d fast %d quarters %d %d %d %d\n",land,rolls,airborne,fresh,rc[1],rc[2],rc[3],rc[4]);
    printf("yaw %d %d. first event by step",minyaw,maxyaw);
    for(int i=1;i<=12;i++)printf(" %d",limits[i]);puts("");
    printf("result count -4 to +4");for(int x:res)printf(" %d",x);puts("");
    for(auto [k,n]:reboundFloor)printf("rebound floor %d count %d\n",k,n);
    for(auto [k,n]:events)printf("after additional bounce code %d at +%d count %d\n",k.first,k.second,n);
    printf("bounce relative %d %d start",bounceA,bounceB);fromBounce.print();
    printf(" bounce");afterBounce.print();puts("");
    printf("third relaunches %d best %.9g\n",third,bestThird);
    printf("latest relative %d %d start",bestA,bestB);restart.print();
    printf(" +%d result %d",latest,finalKind);final.print();puts("");
    if(airborne){
        printf("best relative %d %d landing",topa,topb);via.print();printf(" relaunch q%d",top.q);top.end.print();puts("");
    }
}
