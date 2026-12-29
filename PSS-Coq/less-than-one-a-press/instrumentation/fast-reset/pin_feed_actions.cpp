// Test the 1585 line after an airborne butt slide landing, with no
// additional sideways component. All launches here are supplied.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"

#define PIN_TURN_GEOMETRY_LIBRARY
#include "pin_turn_geometry.cpp"

void aligned(){
    Case base{{1494,-2786,291.1875f,0,-23216,-3376},18,13344,11760,7904,12240};
    int n=0;Best best;map<int,vector<int>> speeds;
    for(int yaw=-23552;yaw<=-22880;yaw+=16)for(int s=289*64;s<=293*64;s++){
        Case c=base;c.start.a=yaw;c.start.s=s/64.f;
        Search t;t.score(c);if(!t.over)continue;
        n++;speeds[yaw].push_back(s);
        best.add(t.close.score,c,t.close.snap);
        if(c.start.s==base.start.s)printf("aligned %d dist %.9g\n",yaw,t.close.score);
    }
    printf("aligned %d\n",n);
    assert(n>0);
    for(auto &[yaw,v]:speeds)printf("yaw %d speeds %.10g..%.10g count %zu\n",yaw,v.front()/64.,v.back()/64.,v.size());
    best.dump("aligned best");
    int gridPass=0;
    for(int x=1486;x<=1515;x++)for(int z=-2809;z<=-2760;z++){
        auto c=best.line;c.start.x=x;c.start.z=z;
        bool passed=stage(c,ideal)==5;
        assert(passed==(x>=1489&&x<=1512&&z>=-2788&&z<=-2765));
        if(passed)gridPass++;
    }
    printf("gridPass %d\n",gridPass);
    int relative=0,groups=0,lastOk=0,lo=0,hi=0;
    for(int a=-32768;a<32768;a+=16){
        auto c=best.line;c.start.d=a;
        bool ok=stage(c,ideal)==5;
        if(ok){
            if(!lastOk){groups++;lo=a;}
            relative++;hi=a+15;
        }
        lastOk=ok;
    }
    printf("full relative success %d groups %d last %d..%d\n",relative,groups,lo,hi);
}
// Entire landing rectangle, including the final Y before snapping.
Step target(){return {{1489,1512},{-1965,-1940},{-2788,-2765}};}
I quarter(bool x,int prev){
    if(prev)return delta(x,-23584,16,I(290.5f,291.5f)+I(-.16f*prev,2.86f*prev));
    I v(1e6,-1e6);
    for(int a:{-23600,-23584}){
        auto f=x?sn:cs;
        v=hull(v,I(290.5f,291.5f)*f(a)+I(9.5f,10.f)*f(a+16384));
    }
    return v*.25f+I(-.002f,.002f);
}
void rewindQ(Step &p,int prev,I vy){
    backward(p,30,50);backward(p,150,50);
    p.x=p.x-quarter(true,prev);p.z=p.z-quarter(false,prev);
    p.y=p.y-vy*.25f+I(-.002f,.002f);
}
void body(Step &p){backward(p,30,24);backward(p,60,50);}
void timer(){
    for(int q=1;q<=4;q++){
        Step p=target();
        // Last quarter is above the previous road, and drops at most
        // 18.75. Use the tighter road height at that query.
        for(int t=0;t<=2;t++){
            for(int i=0;i<(t?4:q);i++){
                rewindQ(p,t,{-75.f,0.f});
                if(t==0&&i==0){
                    assert(p.x.l>1456&&p.x.h<2275&&p.z.l>-2810&&p.z.h< -1800);
                    p.y.l=max(p.y.l,ts[1220].floor(1456,int(p.z.l))-.01f);
                }
            }
            float top=-8192,low=8192;
            set<int> fs;int outside=0;
            for(int x=int(p.x.l);x<=int(p.x.h);x++)
            for(int z=int(p.z.l);z<=int(p.z.h);z++){
                float h=0;int f=floorAt(x,p.y.h,z,h);
                float bottom=0;int g=floorAt(x,p.y.l,z,bottom);
                if(g!=f||bottom!=h||!(g==1220||g==1541)||p.y.h-h>=200.f){
                    outside++;fs.insert(g);fs.insert(f);continue;
                }
                fs.insert(f);top=max(h,top);low=min(h,low);
            }
            printf("timer q-%d",t*4+q);p.show();
            printf(" h %g..%g gap <= %g floors",low,top,p.y.h-low);
            for(auto f:fs)printf(" %d",f);
            printf(" unresolved cells %d\n",outside);
            body(p);
        }
    }
}
void kick(){
    int possible=0,total=0;
    // At most 8192 height in PSS. Every update after 24 full
    // jump-kick movements falls at terminal speed. Even ignoring
    // descent during the first 24, n > 170 cannot start on the map.
    for(auto &tri:ts)if(tri.id)for(auto p:tri.v)assert(p.y<=8192);
    for(int n=0;n<=170;n++)for(int q=1;q<=4;q++){
        Step p=target();
        if(n>24&&p.y.l+(n-24)*74.99f>8193){total++;continue;}
        for(int j=0;j<=n;j++){
            for(int i=0;i<(j?4:q);i++)
                rewindQ(p,j,max(-75.f,20.f-4.f*(n-j)));
            body(p);
            if(p.x.l>8193)break;
        }
        total++;
        p.y=p.y+I(-1,1);
        auto fs=supports(p,false);
        if(!fs.empty()){
            printf("kick n%d q%d",n,q);p.show();
            for(auto f:fs)printf(" %d",f);
            puts("");possible++;
        }
    }
    printf("jump kick possible %d/%d\n",possible,total);
}
int main(){setup();indexCeilings();aligned();timer();kick();}
