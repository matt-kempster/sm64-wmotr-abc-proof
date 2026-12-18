// Ground deceleration only. Test natural turns for each rear X and speed.
#include "pair1198.h"

struct Hit {
    long long n=0;
    double cost=1e10;
    M start{},end{};
    int t=0;
    void add(double c,const M &p,const M &q,int j){
        n++;
        if(c<cost){cost=c;start=p;end=q;t=j;}
    }
    void merge(const Hit& h){
        auto sum=n+h.n;
        if(h.cost<cost)*this=h;
        n=sum;
    }
};
void replay(M m,int ticks,bool verbose){
    for(int j=1;j<=ticks;++j){
        Pair obs;int w=frame(m,obs);
        if(verbose||w||obs.pair){
            printf(" %d:%d",j,w);
            if(verbose){m.print();puts("");}
        }
        if(w<0)break;
    }
}
struct Stats {
    enum {ZONE,ANGLE,FAST,EXACT,WEST,TURN41,T41DIR,T41POS,T41MAX,T89MAX,T89DIR,T89POS,T89BOTH,T89CHAIN,PAIR,DROP,NEAR,DROPMAX,ALL};
    Hit h[ALL];
    long long rows=0,steps=0;
    map<int,Hit> yaws;
    void run(const M &p){
        rows++;
        M m=p;
        int prev=0;
        for(int j=1; j<=110 && abs(m.s)>=301; ++j){
            Pair obs; int w=frame(m,obs);steps++;
            auto keep=[&](int k,double c){h[k].add(c,p,m,j);};
            if(obs.pair)keep(PAIR,-abs(m.s));
            if(w<0){
                if(w==-1 && m.x>0 && m.z< -3800){
                    keep(DROP,hypot(m.x-919,m.z+5599));
                    keep(DROPMAX,-abs(m.s));
                }
                break;
            }
            if(m.x>0 && m.z < -3700 && m.z> -6600){
                if(m.s>0){
                    double d=hypot(m.x-1828.857178,m.z+4838.272461);
                    double a=abs(int(s16(m.a+20696)));
                    if(m.s==320.6427001953125f)keep(EXACT,d);
                    if(m.s>=320.6427f)keep(FAST,d);
                    if(m.f==1512){
                        keep(ZONE,-m.s);
                        keep(ANGLE,a);
                        if(sn(m.a)<0)keep(WEST,-m.s);
                        yaws[m.a].add(-m.s,p,m,j);
                    }
                    if(d<300)keep(NEAR,a);
                }
                if((w==1041||w==1045)&&m.s<0){
                    keep(TURN41,m.s);
                    keep(T41DIR,abs(int(s16(m.a+7328))));
                    keep(T41POS,hypot(m.x-1366.56,m.z+5119.65));
                    if(prev==1185||prev==1186||prev==1187||prev==1188)keep(T41MAX,m.s);
                }
                if((w==1189||w==1190)&&m.s>0){
                    keep(T89MAX,-m.s);
                    keep(T89DIR,abs(int(s16(m.a+14322))));
                    keep(T89POS,hypot(m.x-1903.3,m.z+5795.4));
                    if(prev==1041||prev==1045)keep(T89CHAIN,-m.s);
                    if(m.s==315.6427001953125f)keep(T89BOTH,hypot(m.x-1903.3,m.z+5795.4));
                }
            }
            if(w)prev=w;
        }
    }
    void merge(const Stats &s){
        rows+=s.rows;steps+=s.steps;
        for(int i=0;i<ALL;i++)h[i].merge(s.h[i]);
        for(auto &u:s.yaws)yaws[u.first].merge(u.second);
    }
    void report(){
        printf("starts %lld steps %lld\n",rows,steps);
        auto print=[](string name,const Hit &r){
            printf("%s %lld",name.c_str(),r.n);
            if(r.n){
                printf(" cost %.9g from",r.cost);r.start.print();
                printf(" +%d",r.t);r.end.print();printf(" via");
                replay(r.start,r.t,false);
            }
            puts("");
        };
        int i=0;
        for(string name:{"1512","1512angle","fast","exact","west","41","41dir","41pos","41fromEast","89","89dir","89pos","89exact","89chain","pair","drop","nearAngle","dropMax"})print(name,h[i++]);
        for(auto &u:yaws)print("yaw"+to_string(u.first),u.second);
    }
};
int main(int argc,char **argv){
    init();
    if(argc==6){
        replay({stof(argv[1]),stof(argv[2]),stof(argv[3]),stof(argv[4]),stoi(argv[5]),0},100,true);
        return 0;
    }
    if(argc!=2)return 1;
    string mode=argv[1];
    bool exact=mode=="exact";
    Stats result;
    if(mode=="mouth"){
        // Shift the crossing phase relative to the bend. These hypothetical
        // starts do not presume the last walk can deliver this much speed.
        #pragma omp parallel for ordered schedule(dynamic,1)
        for(int k=0;k<1024;++k){
            Stats batch;
            int yaw=(k-512)*16;
            for(float x=-6868;x<-5844;x+=8)
            for(float z=3744;z<=4064;z+=32)
            for(float speed:{360.f,361.88385f,364.6427f,368.6427f,372.6427f,376.6427f,377.78f}){
                float y;
                int f=floorAt(x,-4320,z,y);
                if(f&&y>=-4600)batch.run({x,y,z,-speed,yaw,f});
            }
            #pragma omp ordered
            result.merge(batch);
        }
        result.report();
        return 0;
    }
    if(!exact&&mode!="broad")return 1;
    #pragma omp parallel
    {
        #pragma omp for schedule(dynamic,1) ordered
        for(int k=0;k<=(exact?13:14*512);k++){
            Stats batch;
            float speed=exact?370.6427001953125f+k:370.f+k/512.f;
            int dx=exact?32:1;
            for(int x=-7586*dx;x<=-5128*dx;x+=exact?1:2)
                batch.run({float(x)/dx,-4587,6475,-speed,0,0});
            #pragma omp ordered
            result.merge(batch);
        }
    }
    result.report();
}
