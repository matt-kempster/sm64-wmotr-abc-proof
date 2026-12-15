// Look for joins to the 1050 sequence from the positions of real controller
// starts. The tested substitution is ONLY signed speed and facing, once.
// Time may shift. Report the join and the final pre-turn position.
#include "../late-1042/search/air.h"
struct Push {
    bool outer=false, pair=false;
    void step(int,float,float,float,int,float,float){outer=false;}
    void touch(int q,float r,int w,float,float,float){
        if(q && r==50 && outer && w==1034)pair=true;
        outer=q && r==50 && w==903;
    }
};
const int turns[]={1050,890,1048,1183,1044,1186,1041,1189};
M goal[22];
bool same(int a,int b){
    return a==b || (a>0 && b>0 && ts[a].ang==ts[b].ang);
}
void setup(){
    M m{1770,-1962.82288f,-2952.72559f,335.6961669921875f,-19727,1584};
    for(int k=0;k<=21;k++){
        goal[k]=m;
        int w=frame(m);
        assert(w==(k%3==0 ? turns[k/3] : 0));
    }
}
void test(int id,int n,const M &m){
    if(m.x<900 || m.x>2600 || m.z > -2500 || m.z < -6100)return;
    for(int k=0;k<=20;k++){
        auto g=goal[k];
        float dx=g.x-m.x,dz=g.z-m.z;
        if(dx*dx+dz*dz>400*400)continue;
        M p=m,arrival{};
        p.a=g.a;p.s=g.s;
        bool ok=true;
        for(int t=k;t<=21;t++){
            if(t==21)arrival=p;
            int w=frame(p);
            if(!same(w,t%3==0?turns[t/3]:0)){ok=false;break;}
        }
        if(!ok || arrival.s!=goal[21].s || arrival.a!=goal[21].a)continue;
        for(int t=1;t<=4;t++){
            Push e;
            int w=frame(p,e);
            if(w==-1 && e.pair && p.x>=919 && t==4){
                printf("%d %d %d",id,n,k);m.print();g.print();arrival.print();p.print();puts("");
            }
            if(w)break;
        }
    }
}
int main(){
    init();setup();
    int id,j,x,y,u,v,n;string name;
    M m;
    while(cin>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        for(int t=n;t<=3689;t++){
            test(id,t,m);
            if(t<3689 && frame(m)<0)break;
        }
    }
}
