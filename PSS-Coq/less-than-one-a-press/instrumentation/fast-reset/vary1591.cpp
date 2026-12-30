// Search JP static geometry with variable full-stick directions after a single
// supplied 1597 slide. Compare fixed first rebound and changing the approach
// even before that rebound. Relative directions are ideal trig-table bins.
// Paths that survive need independent JP pads. No normal-entry assumption.
// Args: number of plans, mode. Modes 0/1 keep/change the first rebound,
// 2 refines the 6M-plan result of mode 1, 3 ignores the plan count.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use checked assertions and ordinary binary32 arithmetic."
#endif
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"

namespace varying {
struct Plan {
    int d[26], size=0;
    int add(int a){assert(size<26);return d[size++]=s16(a&~15);}
    void print()const{printf(" dirs");for(int j=0;j<size;j++)printf(" %d",d[j]);}
};
struct Best {
    long long n=0;
    M point{};Plan plan{};
    float value=-1e9;
    void take(M p,const Plan& trial,float score){
        n++;
        if(value>=score)return;
        point=p;value=score;plan=trial;
    }
    void print(string title) const{
        if(!n)return;
        printf("%s %lld best %.9g",title.c_str(),n,value);point.print();plan.print();puts("");
    }
};
float edge(M p){
    return (690.f*(int(p.x)-5191)+189.f*(int(p.z)-5215))/hypotf(690,189);
}
void ground(M p,Entry &e){
    e.x=p.x;e.z=p.z;
    wall(e.x,p.y+60,e.z,50,0,e.prior);wall(e.x,p.y+30,e.z,24,0,e.prior);
    float h;e.input=p;e.input.f=floorAt(e.x,p.y,e.z,h);
    assert(e.input.f&&p.y+160.f<ceiling(e.x,e.z,h));
}
struct Stats{
    long long total=0;
    map<tuple<int,int,int>,Best> stages;
    Best edgeY,edgeD,speed,topYaw,thirdYaw,leastD,direct;
    map<int,long long> source,fastSource;
    void step(int i,int kind,M p,const Plan& trial){
        stages[{i,kind,p.f}].take(p,trial,p.s);
        if(i==2&&kind==-3&&p.f==1591&&p.s>=300){
            edgeY.take(p,trial,p.y);
            edgeD.take(p,trial,-edge(p));
            topYaw.take(p,trial,p.a);
        }
        if(i==2&&kind==0)speed.take(p,trial,p.s);
        if(i==2&&kind==0&&p.s>=300){
            thirdYaw.take(p,trial,p.a);
            leastD.take(p,trial,-edge(p));
        }
    }
    void show(){
        printf("trials %lld\n",total);
        for(auto &[k,v]:stages){
            auto [i,r,f]=k;
            v.print("stage "+to_string(i)+" event "+to_string(r)+" floor "+to_string(f));
        }
        edgeD.print("nearest inner edge on 1591");
        edgeY.print("highest 1591 landing");
        topYaw.print("largest heading landing");
        speed.print("fastest third launch");
        for(auto [f,k]:source)printf("third from %d count %lld above 300 %lld\n",f,k,fastSource[f]);
        thirdYaw.print("third launch max yaw");
        leastD.print("third launch least D");
        direct.print("direct 1591 third launch");
    }
};
void attempt(Stats& out, mt19937& gen,int mode,int n){
    out.total++;
    Plan trial{};
    M p{4868.5f,-345.547089f,5743.5f,320.110046f,27200,1597};
    for(int i=0;i<3;i++){
        Entry e{};ground(p,e);
        int a=gen()&65535;
        if(!i&&!mode)a=0;
        if(i==2&&n%8==0)a=16384;
        if(i==2&&n%8==1)a=0;
        Motion mv=slide303(e.input,trial.add(a),1);
        Contacts c;Exit launch;
        if(!roll(e,mv,c,launch))return;
        if(i==2){
            out.source[p.f]++;
            out.fastSource[p.f]+=(launch.end.s>=300);
            if(p.f==1591)out.direct.take(launch.end,trial,launch.end.s);
        }
        p=launch.end;
        out.step(i,0,p,trial);
        if(i==2)return;
        Air flight{p};
        for(int k=0;k<10;k++){
            int d=gen()&65535;
            if(!i&&!k&&!mode)d=-16384;
            if(i==1&&n%8==0)d=16384;
            int r=flight.test(trial.add(d));p=flight.m;
            if(r!=1)out.step(i+1,r,p,trial);
            if(r==1||r==2)continue;
            if(r!=-3)return;
            break;
        }
        if(flight.t>=10)return;
    }
}
// Refine the strongest third departure without requiring the same first
// rebound. Keep independent objectives and test the following air inputs.
void refine(mt19937& gen,int count){
    Stats stats;
    Plan seed{{1264,-15632,22688,-3968,-7088,19568,4816},7};
    Best follow[2];
    for(int k=0;k<count;k++){
        Plan plan=seed;
        if(k){
            auto &candidate=(k%4==1?stats.thirdYaw:(k%4==2?stats.leastD:stats.speed));
            if(k%4&&candidate.n)plan=candidate.plan;
            for(int l=gen()%5;l>=0;l--){
                int j=gen()%7;
                plan.d[j]=s16(plan.d[j]+(int(gen()%1001)-500)*(1<<(gen()%5)))&~15;
            }
        }
        M p{4868.5f,-345.547089f,5743.5f,320.110046f,27200,1597};
        Plan trial{};
        for(int i=0;i<=3;i++){
            Entry e{};ground(p,e);
            int d=i==3?(gen()&65535):plan.d[i*3];
            auto mv=slide303(e.input,trial.add(d),1);
            Contacts c;Exit launch;
            if(!roll(e,mv,c,launch))break;
            if(i==2){
                stats.source[p.f]++;stats.fastSource[p.f]+=(launch.end.s>=300);
                if(p.f==1591)stats.direct.take(launch.end,trial,launch.end.s);
            }
            p=launch.end;
            stats.step(i,0,p,trial);
            if(i==3)break;
            Air a{p};
            int r=1;
            for(int j=0;j<(i<2?2:10);j++){
                int dir=i<2?plan.d[i*3+1+j]:(k%4==2?16384:int(gen()&65535));
                r=a.test(trial.add(dir));p=a.m;
                if(i<2&&r!=(j?-3:2))break;
                if(r!=1)stats.step(i+1,r,p,trial);
                if(r!=1&&r!=2)break;
            }
            if(r!=-3||trial.size!=i*3+3)break;
            if(i==2&&p.f==1591&&p.s>=300){
                follow[0].take(p,trial,p.a);
                follow[1].take(p,trial,-edge(p));
            }
        }
    }
    stats.total=count;stats.show();
    follow[0].print("after third max yaw");follow[1].print("after third min D");
}
// Calibrate four JP landings. Keep the recorded camera and stored slideYaw
// fixed. Replace facing and the aligned velocity together in 16-unit bins.
// For each bin exhaust the ordinary unsquished stick directions and sizes.
// Ground displacement and positive speed depend on the velocity bin.
// Facing differences within a bin can change outgoing facing but cannot
// change whether these four ground quarters include a departure.
void threshold(M p,int stored,int cam){
    struct Pad { int x,y,d;float mag; };
    map<pair<int,float>,Pad> pads;
    auto adjust=[](int r){return float(r<=-8?r+6:r>=8?r-6:0);};
    for(int x=-128;x<128;x++)for(int y=-128;y<128;y++){
        float u=adjust(x),v=adjust(y),n=sqrtf(u*u+v*v);
        if(n>64.f){u*=64.f/n;v*=64.f/n;n=64.f;}
        int d=n?(s16(angle(-v,u)+cam-stored)&~15):0;
        float mag=(n/64.f)*(n/64.f);
        pads.emplace(make_pair(d,mag),Pad{x,y,d,mag});
    }
    printf("recorded landing");p.print();printf(" stored %d camera %d classes %zu\n",stored,cam,pads.size());
    int base=p.a;assert(p.f==1591);
    for(int delta=0;delta<16384;delta+=16){
        bool yes=false;int near=65536;
        for(int sign:{1,-1}){
            if(!delta&&sign<0)continue;
            int a=(base&~15)+sign*delta;
            p.a=sign>0?max(a,base):a+15;
            Entry e{};ground(p,e);assert(e.x==p.x&&e.z==p.z&&e.input.f==p.f);
            int launches=0,fast=0;float top=0,maxSpeed=0,minDot=1e9;
            Pad fastest{};Exit winner{};Motion win{};
            for(auto [k,pad]:pads){
                Motion mv=slide303(e.input,pad.d,pad.mag);
                maxSpeed=max(maxSpeed,mv.s);
                minDot=min(minDot,690.f*mv.vx+189.f*mv.vz);
                Contacts c;Exit launch;
                if(!roll(e,mv,c,launch))continue;
                launches++;
                if(mv.s<300)continue;
                fast++;
                if(mv.s>top){top=mv.s;fastest=pad;winner=launch;win=mv;}
            }
            if(!delta||fast)printf("face %d minimum dot %.9g speed %.9g departures %d fast %d\n",p.a,minDot,maxSpeed,launches,fast);
            if(fast){
                int diff=abs(p.a-base);
                near=min(near,diff);yes=true;
                printf("delta %d stick %d %d rel %d mag %.9g velocity %.9g %.9g launch q%d",diff,fastest.x,fastest.y,fastest.d,fastest.mag,win.vx,win.vz,winner.q);
                winner.end.print();puts("");
            }
        }
        if(yes){printf("closest heading change %d\n",near);return;}
    }
    puts("no departure within a quarter turn");
}
}
int main(int argc,char**argv){
    init();indexCeilings();
    using namespace varying;
    assert(argc==3);
    int count=atoi(argv[1]),mode=atoi(argv[2]);
    assert(count>=0&&mode>=0&&mode<=3);
    mt19937 gen(1591+mode);Stats stats;
    if(mode==2){refine(gen,count);return 0;}
    if(mode==3){
        threshold({5193.53759765625f,-243.9205780029297f,5208.28125f,311.17169189453125f,27207,1591},27023,-6144);
        threshold({5191.8935546875f,-245.0000457763672f,5215.05810546875f,305.40692138671875f,27086,1591},27232,-6144);
        threshold({5272.033203125f,-221.2262725830078f,5074.63720703125f,311.5629577636719f,27217,1591},27217,-8671);
        threshold({5248.240234375f,-221.86300659179688f,5070.00732421875f,301.0456237792969f,28794,1591},27770,-8337);
        return 0;
    }
    for(int n=0;n<count;n++)attempt(stats,gen,mode,n);
    stats.show();
}
