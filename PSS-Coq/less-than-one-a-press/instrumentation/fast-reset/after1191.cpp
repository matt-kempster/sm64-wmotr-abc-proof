// Static ground steps after 1191. Grant headings at the exit and
// distinguish contact, true reflection, drop and T11 pair.
#include "flight1033.h"
constexpr float speed=319.7767333984375f;
const M exact{1358.294921875f,-2300.054443359375f,-6423.3779296875f,-speed,32706,1501};
struct Track {
    int prev=0,pair=0,contact=0,q=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int j,float r,int i,float,float,float){
        if(prev==903&&j&&r==50&&(i==1034||i==1038))pair=i;
        if(i==1041||i==1045)contact=i;
        prev=j&&r==50?i:0;
        q=j;
    }
};
struct Best {
    long n=0;
    double score=1e10;
    M b{},e{};
    int k=0,last=0;
    void add(double d,M start,M m,int t,int w,long count=1){
        n+=count;
        if(d<score){score=d;b=start;e=m;k=t;last=w;}
    }
};
struct Summary {
    long rows=0;
    map<string,Best> stats;
    void fly(M b,M drop,int k){
        // Center or eight full-stick directions relative to the facing,
        // switching once after three updates of freefall.
        for(int a=-8192;a<=57344;a+=8192)for(int c=-8192;c<=57344;c+=8192){
            M u=drop;
            Flight tr;
            int w=tr.trace(u,a,c);
            auto record=[&](const char* key){stats[key].add(-abs(u.s),b,u,k,w);};
            record("flights");
            if(tr.brushed)record("over1033");
            if(w==1033)record("land1033");
            if(tr.pair)record("air-pair");
            if(w==1023||w==1028||w==1032||w==1036)record("adjacent");
        }
    }
    void run(M b,bool trace=false){
        rows++;
        M m=b; int turns=0,last=0;
        for(int k=1;k<=15;k++){
            Track q;
            int w=frame(m,q);
            if(trace){printf("%d %d %d %d",k,w,q.contact,q.pair);m.print();puts("");}
            auto note=[&](const char* key,double d){stats[key].add(d,b,m,k,w);};
            double d=hypot(m.x-1353.7308349609375,m.z+5175.11767578125);
            int err=abs(int(s16(m.a+7602)));
            if(q.pair){
                note("pair",-m.s);
                if(w==-1&&m.x>=919&&m.s>0)note("launch",-m.s);
            }
            if(w<0){
                if(w==-1){
                    note("air",hypot(m.x-919,m.z+5600));
                    if(k<=4){note("early-air",d);fly(b,m,k);}
                }else note("unsupported",k);
                break;
            }
            if(k==4){
                note("end",d);
                if(m.s<0){
                    if(turns+(w>0)>=2)note("two-turns",d);
                    if(d<=3)note("near",err);
                    if(m.a>=-7616&&m.a<=-7601)note("bin",d);
                    if(q.contact&&turns)note("extra-contact",d);
                    if((w==1041||w==1045)&&turns)note("extra-turn",d);
                }
            }
            if(w){
                if((w==1189||w==1190)&&m.s>0){
                    note("positive",hypot(m.x-1889.55,m.z+5818.74));
                    if(last==1041||last==1045)note("exit",abs(int(s16(m.a+14048))));
                }
                ++turns;last=w;
            }
        }
    }
    void merge(const Summary& s){
        rows+=s.rows;
        for(auto &[key,t]:s.stats)stats[key].add(t.score,t.b,t.e,t.k,t.last,t.n);
    }
    void show(){
        printf("starts %ld\n",rows);
        for(auto &[key,t]:stats){
            printf("%s %ld %.6f",key.c_str(),t.n,t.score);t.b.print();
            printf(" to %d %d",t.k,t.last);t.e.print();puts("");
        }
        fflush(stdout);
    }
};
int main(int argc,char**argv){
    init();
    if(argc==5){
        M b{stof(argv[1]),-1900,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        b.f=floorAt(b.x,b.y,b.z,b.y);
        Summary s;s.run(b,true);return 0;
    }
    if(argc==1){
        for(int sign:{-1,1}){
            Summary s;
            for(int i=-32768;i<=32767;i++){
                M m=exact;m.s=sign*speed;m.a=i;s.run(m);
            }
            s.show();
        }
        return 0;
    }
    int sign=stoi(argv[1]);
    auto &p=ts[1191];
    Summary total;
    #pragma omp parallel
    {
        Summary local;
        #pragma omp for schedule(dynamic,1)
        for(int i=999;i<=1683;i++){
            float x=i,z=(50-p.o-p.x*x)/p.z;
            M b{x,-1900,z,sign*speed,0,0};
            b.f=floorAt(x,b.y,z,b.y);
            if(!b.f||b.y< -2450||b.y> -2100)continue;
            for(int a=-32768;a<32768;a+=8){
                int delta=abs(int(s16(p.ang-a)));
                if((sign>0?delta:32768-delta)>=10922)continue;
                b.a=a;local.run(b);
            }
        }
        #pragma omp critical
        total.merge(local);
    }
    total.show();
}
