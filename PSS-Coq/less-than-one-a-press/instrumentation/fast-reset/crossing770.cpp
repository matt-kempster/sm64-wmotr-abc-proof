// Compare the crossing times from the controller start after 3618.
// Ground deceleration only, using the PSS surface table.
#include "../late-1042/search/motion.h"

const M start{-6038.42041015625f,-4471.38232421875f,2850.728759765625f,-357.783843994140625f,-5720,1585};

struct Route {
    M from{}, on1191{};
    int wall[80]{}, when[80]{}, n=0;
    int join=0;
    bool match(int count) const {
        static constexpr int expected[]={770,779,770,1130,1139,997,1198,1191};
        return count<=n && equal(wall,wall+count,expected);
    }
    bool crosses(int count) const {
        return match(count) && when[0]==1 && (count<2 || when[1]==6) && (count<3 || when[2]==11);
    }
    void print() const {
        printf("from");from.print();
        for(int j=0;j<n;++j)printf(" %d@%d",wall[j],3618+when[j]);
        if(join){printf(" 1191");on1191.print();}
        puts("");
    }
};

Route trace(M p,int steps=80,bool show=false,bool on770=false){
    Route r;
    r.from=p;
    if(on770){r.wall[0]=770;r.when[0]=1;r.n=1;}
    for(int n=on770?2:1;n<=steps;++n){
        int w=frame(p);
        if(show && (n<=13 || w)){printf("%d %d",3618+n,w);p.print();puts("");}
        if(w<0)break;
        if(!w)continue;
        r.wall[r.n]=w;r.when[r.n++]=n;
        if(w==1191){r.join=n;r.on1191=p;break;}
    }
    return r;
}

void speed(){
    // Every float in this interval is an integer multiple of 2^-15.
    for(int k:{2,3}){
        int hits=0;
        bool was=false;
        for(int i=int(-start.s*32768);i<=380*32768;++i){
            M p=start;p.s=-i/32768.f;
            auto r=trace(p,k==2?6:11);
            bool pass=r.crosses(k);
            if(pass!=was){
                printf("turns %d speed %.12f pass %d\n",k,-p.s,pass);
                if(pass)trace(p).print();
                was=pass;
            }
            hits+=pass;
        }
        printf("turns %d total %d\n",k,hits);
    }
}

void angles(){
    int first=0,both=0,ordered=0,eight=0,any=0;
    bool was=false,one=false;
    for(int a=-32768;a<=32767;++a){
        M p=start;p.a=a;
        Route r=trace(p);
        first+=r.crosses(2);
        if(one!=r.crosses(2)){
            one=!one;printf("first heading %d pass %d\n",a,one);
        }
        bool pass=r.crosses(3);
        if(pass!=was){
            printf("heading %d pass %d\n",a,pass);
            trace(p).print();
            was=pass;
        }
        both+=pass;
        ordered+=r.match(8);
        eight+=pass && r.match(8);
        any+=r.join>0;
    }
    printf("facings first %d both %d order %d order and both %d any1191 %d\n",first,both,ordered,eight,any);
}

bool finalThree(const Route &r){
    return r.n>=3 && r.join>0 && r.wall[r.n-3]==997 && r.wall[r.n-2]==1198;
}
void scores(){
    // Classify the original controller yaw and nearby alternatives.
    for(int grid=0;grid<4;++grid){
        Route fast, exact, timely, ordered, reference;
        map<int,set<int>> hits;
        map<pair<int,int>,int> legs;
        int trials=0, reached=0, finish=0, finish5=0, path=0, path5=0;
        set<int> times;
        float low=1e6,high=-1e6;
        auto report=[&](Route r){
            ++trials;
            if(grid==1 && r.match(3))++legs[{r.when[1]-1,r.when[2]-r.when[1]}];
            if(r.join<=0 || r.on1191.s>=0)return;
            ++reached;
            auto top=[&](Route &q){if(!q.join || r.on1191.s<q.on1191.s)q=r;};
            top(fast);
            if(!finalThree(r))return;
            ++finish;
            top(exact);
            if(r.crosses(3)){
                ++finish5;
                top(timely);
            }
            if(!r.match(8))return;
            ++path;
            top(ordered);
            if(r.crosses(3)){
                ++path5;
                top(reference);
                if(grid==2){
                    assert(r.join==55);
                    hits[s16(-32768-r.from.a)].insert(int(r.from.z));
                }
            }
            times.insert(r.join);
            float v=grid==0?r.from.a:grid==1?r.from.z:grid==2?s16(-32768-r.from.a):-r.from.s;
            low=min(low,v);high=max(high,v);
        };
        M p=start;
        if(grid==0){
            for(int a=-32768;a<=32767;++a){p.a=a;report(trace(p));}
            for(int a:{-5841,-5842,-5839}){p.a=a;trace(p).print();}
        }
        if(grid==1 || grid==2){
            for(int a=grid==1?-5720:-6080;a<=(grid==1?-5720:-5460);++a){
                p=start;p.a=a;
                if(frame(p)!=770)continue;
                int step=grid==1?32:1;
                for(int i=1850*step;i<=2650*step;++i){
                    p.z=float(i)/step;p.f=floorAt(p.x,-4100,p.z,p.y);assert(p.f);
                    report(trace(p,80,false,true));
                }
            }
        }
        if(grid==3){
            for(int i=int(-start.s*32768);i<=380*32768;++i){
                p.s=-i/32768.f;
                report(trace(p));
            }
        }
        printf("grid %d trials %d negative %d final %d final5 %d original %d original5 %d times",grid,trials,reached,finish,finish5,path,path5);
        for(int t:times)printf(" %d",3618+t);
        printf(" order bounds %.9f .. %.9f\n",low,high);
        for(Route r:{fast,exact,timely,ordered,reference})if(r.join)r.print();
        for(auto [t,c]:legs)printf("legs %d %d count %d\n",t.first,t.second,c);
        for(const auto &[a,zs]:hits){
            printf("joint yaw %d Z %d .. %d count %zu\n",a,*zs.begin(),*zs.rbegin(),zs.size());
            if(a==hits.rbegin()->first || a==hits.begin()->first){
                M b=start;b.a=a;
                M t=b;
                int w=frame(t);assert(w==770);
                b.z+=*zs.rbegin()-t.z;
                b.f=floorAt(b.x,-4100,b.z,b.y);
                puts("target from before 770");
                auto full=trace(b,80,true);
                assert(full.crosses(3) && full.match(8) && full.join==55);
                full.print();
            }
        }
        fflush(stdout);
    }
}

int main(){
    init();
    trace(start,80,true).print();
    angles();
    speed();
    scores();
}
