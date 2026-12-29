// Reverse the velocity updates from the aligned 1541 arrival. Keep only
// examples that also play forward through the static PSS collision calculator.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"
const int ids[]={1548,1549,1550,1552,1553,1597,1599,1601,1602,1606,1612,1614,1615,1619};
struct Link{
 int i,n,q,split,d,e;
 float s=1e6;
 M at{},end{};
 int dir(int j)const{return j<=split?d:e;}
 void print()const{
    printf("i%d n%d q%d split%d dirs%d,%d start ",i,n,q,split,d,e);at.print();printf(" -> ");end.print();puts("");
 }
};
bool dumpAll;
struct Stats{
 long long visits=0,reverse=0,real=0,survive=0,land=0,clear=0;
 Link best;
 map<int,int>dead;
 void tryline(Link v,M m){
    visits++;
    float y=ts[m.f].floor(m.x,m.z);
    float h;
    if(floorAt(m.x,y,m.z,h)!=m.f||fabs(h-y)>.1f)return;
    m.y=h;real++;
    Air a{m};a.t=a.bounce=v.i;a.vy=2*v.i;
    for(int j=1;j<=v.n;j++){
        int r=a.test(v.dir(j));
        if(r!=1){dead[r]++;return;}
    }
    survive++;
    if(a.test(v.dir(v.n+1))!=-3||a.m.f!=1541)return;
    land++;
    Case c{{a.m.x,a.m.z,a.m.s,0,a.m.a,-3376},18,13344,11760,7904,12240};
    if(stage(c,ideal)!=5)return;
    clear++;
    if(dumpAll)printf("contact %d %d %.9g %.9g %.9g %d\n",m.f,v.i,m.x,m.z,m.s,m.a);
    if(m.s<best.s){best=v;best.s=m.s;best.at=m;best.end=a.m;}
 }
};
int main(int argc,char**argv){
 dumpAll=argc>1&&string(argv[1])=="all";
 init();indexCeilings();
 static Stats stat[2048]{};
 const float x=1494,z=-2786,goal=291.265625f;
 for(int n=26;n<=32;n++) for(int q=1;q<=4;q++)
 for(int split=0;split<=n;split++)for(int d=0;d<=32768;d+=512)for(int e=0;e<=32768;e+=256){
    int yaw=-23216;
    float s=goal,px=x,pz=z;
    Link link{0,n,q,split,d,e};
    for(int j=n+1;j>0;j--){
        int a=link.dir(j);
        float portion=j==n+1?q*.25f:1.f;
        px-=portion*(s*sn(yaw));pz-=portion*(s*cs(yaw));
        float w=512.f*sn(a);
        int old=s16(yaw-int(w));
        if(s16(int(old+w))!=yaw)old=s16(old-1);
        if(s16(int(old+w))!=yaw)old=s16(old+2);
        if(s16(int(old+w))!=yaw)goto next;
        yaw=old;s=(s+1-1.5f*cs(a))+.35f;
    }
    if(pz>=4564&&pz<=6742&&px>1454&&px<5738)
    for(int f:ids)if(ts[f].contains(px,pz)){
        auto &a=stat[f];a.reverse++;
        float y=ts[f].floor(px,pz);
        for(int i=1;i<=min(6,33-n);i++){
            float h=y;
            for(int j=0;j<n;j++)h+=max(-75,2*i-4*j);
            h+=max(-75,2*i-4*n)*q*.25f;
            if(h> -1939||h< -1965)continue;
            link.i=i;a.tryline(link,{px,y,pz,s,yaw,f});
        }
    }
    next:;
 }
 for(int f:ids){
    auto &a=stat[f];
    printf("floor %d xz%lld y%lld selected%lld stayed%lld landed%lld overlap%lld",f,a.reverse,a.visits,a.real,a.survive,a.land,a.clear);
    for(auto [k,v]:a.dead)printf(" r%d:%d",k,v);puts("");
    if(a.clear)a.best.print();
 }
}
