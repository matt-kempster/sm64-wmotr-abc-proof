// Earlier alternative to 1008. Grant a radius-50 departure on 997.
// Retain the comparison speed schedule and the one change after 1041.
#include "../late-1042/search/motion.h"
struct Query {
    int last=0;
    bool pair=false,glance=false;
    void step(int,float,float,float,int,float,float){last=0;}
    void touch(int q,float r,int w,float,float,float){
        if(last==903&&r==50&&w==1034)pair=true;
        if(q&&w==1041&&r==50)glance=true;
        last=q&&r==50?w:0;
    }
};
bool finish(M m){
    m.a=-7602;
    if(frame(m)||frame(m)||frame(m)!=1189)return false;
    if(frame(m)||frame(m)||frame(m))return false;
    Query q;
    return frame(m,q)==-1&&q.pair&&m.x>=919;
}
struct Route {
    int outer;
    M turn,mid,end;

    // Only the 1041 glance is required. All other listed contacts turn.
    bool trace(M m,int ticks,bool allow1192){
        for(int t=1;t<ticks;t++)if(frame(m))return false;
        outer=frame(m);
        if(outer!=1205&&outer!=1195)return false;
        turn=m;
        if(frame(m)||frame(m)||frame(m)!=1014)return false;
        if(frame(m)||frame(m)||frame(m)||frame(m)!=1201)return false;
        mid=m;
        for(int j=1;j<=13;j++){
            int v=frame(m);
            if(j==10){
                if(v!=1191&&!(allow1192&&v==1192))return false;
            }else if(v)return false;
        }
        Query obs;
        if(frame(m,obs)||!obs.glance)return false;
        end=m;
        return true;
    }
};
void incoming(int h){
    // 997 normal -27572, so the two positive signed facings sum to 10392.
    int count=0,trials=0;
    for(int i=-1920*8;i<=-1810*8;i++){
        for(int j=-3620*8;j<=-3510*8;j++){
            M b{i/8.f,-1900,j/8.f,340.7767333984375f,10392-h,0};
            b.f=floorAt(b.x,b.y,b.z,b.y);
            if(!b.f||b.y< -3250||b.y> -2800)continue;
            trials++;
            M m=b;
            if(frame(m)!=997||m.a!=h)continue;
            Route r;
            if(!r.trace(m,3,false)||!finish(r.end))continue;
            if(count<4){
                printf("approach %d",r.outer);
                b.print();m.print();r.turn.print();r.mid.print();r.end.print();puts("");
            }
            count++;
        }
    }
    cout<<"incoming "<<10392-h<<" trials "<<trials<<" hits "<<count<<endl;
}
int main(){
    init();
    const auto &p=ts[997];
    for(int ticks:{3,4}){
        long started=0,contacts=0,success=0;
        set<int> headings;
        for(int i=-1918*16;i<=-1385*16;i++){
            float x=i/16.f,z=(50-p.o-p.x*x)/p.z;
            if(z< -3464||z> -3185)continue;
            M start{x,-1900,z,-336.7767333984375f-ticks,0,0};
            start.f=floorAt(x,start.y,z,start.y);
            if(!start.f||start.y< -3250||start.y> -2800)continue;
            for(int a=1876;a<=1984;a++){
                start.a=a;
                started++;
                Route r;
                if(!r.trace(start,ticks,true))continue;
                contacts++;
                if(finish(r.end)){
                    headings.insert(a);
                    success++;
                }
            }
        }
        printf("ticks %d trials %ld glance %ld success %ld yaws",ticks,started,contacts,success);
        for(int a:headings)printf(" %d",a);
        puts("");
    }
    incoming(1920);
    incoming(1889);
}
