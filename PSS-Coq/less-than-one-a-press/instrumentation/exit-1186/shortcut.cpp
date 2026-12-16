// JP static screen using air-1044/starts.py. One controller prefix per row.
// The heading and motion comparisons below are diagnostic preparations only.
#include "../late-1042/search/motion.h"

constexpr float speed=323.6961669921875f;
constexpr int yaw=-19971;
constexpr float targetX=1487.043212890625f, targetZ=-4239.21337890625f;

struct Push {
    bool outer=false, pair=false;
    void step(int,float,float,float,int,float,float){outer=false;}
    void touch(int q,float r,int w,float,float,float){
        if(q && r==50 && outer && w==1034)pair=true;
        outer=q && r==50 && w==903;
    }
};

// Require the four turns at the standard offsets, then the airborne pair.
bool chain(M p){
    const int turns[]={1044,0,0,1186,0,0,1041,0,0,1189,0,0,0,-1};
    for(int t=0;t<14;t++){
        Push h;
        int w=frame(p,h);
        if(w!=turns[t] && !(w==1049 && t==0))return false;
        if(t==13)return h.pair && p.x>=919;
    }
    return false;
}

// Permit different timing or intervening walls after turning on 1044/1049.
struct Angles {
    int calls=0, headings=0, turns=0, pairs=0, airborne=0;
    void vary(M m,int id,int sample){
        calls++;
        for(int a=-32768;a<32768;a++){
            headings++;
            M p=m;
            p.a=a;
            int first=frame(p);
            if(first!=1044 && first!=1049)continue;
            turns++;
            for(int k=2;k<=20;k++){
                Push h;
                int w=frame(p,h);
                if(h.pair){
                    pairs++;
                    if(w==-1)airborne++;
                    printf("pair %d %d %d %d %d",id,sample,a,k,w);
                    p.print();puts("");
                    break;
                }
                if(w<0)break;
            }
        }
    }
};

int main(){
    ios::sync_with_stdio(false);
    init();
    M m;
    int id,j,x,y,u,v,n,starts=0,visits=0,visitors=0,west=0;
    string name;
    Angles angles;
    double nearest=INFINITY;
    int won[4]={};
    float maxSpeed=0, maxWest=0;
    while(cin>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        bool visited=false;
        starts++;
        for(int t=n;t<=3795;t++){
            double d=hypot(double(m.x)-targetX,double(m.z)-targetZ);
            if(fabsf(m.s)>=speed && d<nearest){
                nearest=d;
                printf("near %d %d %.10f",id,t,d);
                m.print();puts("");
            }
            if(m.x>=1450 && m.x<=1800 && m.z>=-4270 && m.z<=-4225){
                visits++;
                visited=true;
                bool southwest=m.s>0 && sn(m.a)<0 && cs(m.a)<0;
                if(southwest)west++;
                if(fabsf(m.s)>maxSpeed || (southwest && m.s>maxWest)){
                    printf("record %d %d %d",id,t,southwest);
                    m.print();puts("");
                }
                maxSpeed=max(maxSpeed,fabsf(m.s));
                if(southwest)maxWest=max(maxWest,m.s);
                for(int k=0;k<4;k++){
                    M p=m;
                    if(k&1)p.s=speed;
                    if(k&2)p.a=yaw;
                    if(chain(p)){
                        won[k]++;
                        printf("chain %d %d %d",id,t,k);m.print();puts("");
                    }
                }
                if(fabsf(m.s)>=306)angles.vary(m,id,t);
            }
            if(t==3795 || frame(m)<0)break;
        }
        visitors+=visited;
    }
    printf("starts %d, region %d from %d, positive west and decreasing Z %d\n",
           starts,visits,visitors,west);
    printf("chain unchanged %d speed %d yaw %d both %d\n",won[0],won[1],won[2],won[3]);
    printf("angle cases %d headings %d turns %d pairs %d airborne %d\n",
           angles.calls,angles.headings,angles.turns,angles.pairs,angles.airborne);
}
