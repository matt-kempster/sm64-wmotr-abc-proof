// Test which exact controller positions could support two changes
// of direction. Supplying yaw is a comparison, never a controller input.
#include "../late-1042/search/motion.h"
struct Q {
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int i,float,float,float){
        if(prev==903&&q&&r==50&&(i==1034||i==1038))pair=i;
        prev=q&&r==50?i:0;
    }
};
bool finish(M m,int h){
    m.a=h;
    if(frame(m)||frame(m)||frame(m)!=1189)return false;
    if(frame(m)||frame(m)||frame(m))return false;
    Q q;return frame(m,q)==-1&&q.pair==1034&&m.x>=919;
}
void offsets(){
    init();
    const auto &p=ts[1205];
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<=130;i++){
        int a=i==129?18036:i==130?17692:17408+i*8;
        double best=1e9;
        int count=0;
        M first{},near{},q{};
        for(int j=-4417*128;j<=-4136*128;j++){
            float z=j/128.f;
            M m{(50-p.o-p.z*z)/p.x,-1900,z,336.7767333984375f,a,0};
            m.f=floorAt(m.x,m.y,z,m.y);
            if(!m.f||m.y< -3200||m.y> -2800)continue;
            M start=m;
            if(frame(m)||frame(m)||frame(m)!=1014)continue;
            if(frame(m)||frame(m)||frame(m)||frame(m)!=1201)continue;
            M mid=m;
            bool ok=true;int turned=0;
            for(int k=3662;k<=3675;k++){
                int w=frame(m);
                if(w==1191||w==1192)turned++;
                else if(w){ok=false;break;}
            }
            if(!ok||turned!=1)continue;
            double d=hypot(m.x-1353.73083,m.z+5175.11768);
            if(d<best){best=d;first=start;near=m;q=mid;}
            if(d<5&&finish(m,-7602)){
                if(!count){
                    #pragma omp critical
                    {printf("hit %d",a);start.print();mid.print();m.print();puts("");}
                }
                count++;
            }
        }
        if(best<25||count||a==18036||a==17692){
            #pragma omp critical
            {printf("aim %d n%d miss%.6f",a,count,best); first.print();q.print();near.print();puts("");}
        }
    }
}
void compare(string input){
    ifstream in(input);assert(in);
    int id;M m; map<string,pair<double,string>> best;
    map<string,long> counts;
    while(in>>id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        bool prev=false;string turns;
        for(int k=1;k<=90&&abs(m.s)>=300;k++){
            int w=frame(m);if(w<0)break;
            if(w)turns+="."+to_string(w);
            auto record=[&](string name,double score){
                counts[name]++;
                if(!best.count(name)||score<best[name].first){
                    ostringstream os;os<<id<<" "<<k<<" "<<setprecision(10)<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<turns;
                    best[name]={score,os.str()};
                }
            };
            if(m.s<0&&m.x<0&&m.z< -3000){
                double d=hypot(m.x+1720,m.z+3962.75);
                if(m.s<=-337.69f)record("fast",d);
                if(m.s<=-337.69f&&abs(m.a-1920)<=500)record("aim",d);
                if(d<=200)record("near",m.s);
            }
            if((w==1205||w==1195)&&m.s>0){
                record("outer",-m.s);
                if(m.s>=336.69f)record("early",abs(m.a-17648));
            }
            if(w==1014&&m.s<0){
                if(prev)record("transfer",m.s);
                record("1014",m.s);
            }
            if(w)prev=w==1205||w==1195;
            if(m.s<0&&m.x>1250&&m.x<1500&&m.z< -4850&&m.z> -5350){
                record("speeds",m.s);
                for(int h=-8032;h<=-7040;h+=16)for(int f:{h,h+14,h+15})
                    if(finish(m,f))record("one_change",m.s);
            }
        }
    }
    for(auto &[name,t]:best)cout<<name<<" "<<counts[name]<<" "<<t.first<<" "<<t.second<<"\n";
}
int main(int argc,char**argv){
    if(argc==1){offsets();return 0;}
    if(string(argv[1])!="before"){init();compare(argv[1]);return 0;}
    init();
    for(int h=1888;h<=1984;h+=8){
        int count=0;double miss=1e9;
        for(int i=-4100*256;i<=-3880*256;i++){
            float z=i/256.f;
            M m{-1720,-1800,z,-337.7767333984375f,h,0};
            m.f=floorAt(m.x,m.y,m.z,m.y);
            if(!m.f||m.y< -3200||m.y> -2800)continue;
            M b=m;
            int w=frame(m);
            if(w!=1205&&w!=1195)continue;
            M p=m;
            if(frame(m)||frame(m)||frame(m)!=1014)continue;
            if(frame(m)||frame(m)||frame(m)||frame(m)!=1201)continue;
            M q=m;
            bool ok=true;int turned=0;
            for(int k=3662;k<=3675;k++){
                int t=frame(m);
                if(t==1191||t==1192)turned++;
                else if(t){ok=false;break;}
            }
            if(!ok||turned!=1)continue;
            double d=hypot(m.x-1353.73083,m.z+5175.11768);
            miss=min(miss,d);
            if(d<5&&finish(m,-7602)){
                if(!count){
                    printf("hit %d %d",h,w);b.print();p.print();q.print();m.print();puts("");
                }
                count++;
            }
        }
        printf("aim %d %d %.6f\n",h,count,miss);
    }
}
