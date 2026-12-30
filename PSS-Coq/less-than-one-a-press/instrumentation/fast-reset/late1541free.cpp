#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
namespace late {
I fcomp(Arrival a,int prev,bool xaxis){
    I s=a.speed+I(-.16f*prev,2.86f*prev);
    I v=empty;
    for(int d=a.low&~15;d<=a.high;d+=16){
        auto trig=xaxis?sn:cs;
        v=hull(v,s*trig(d)+I(-10,10)*trig(d+16384));
    }
    return v*.25f+I(-.002f,.002f);
}

// With a transfer in the last 1..3 moves the reverse box still sees the
// road, so the transfer cannot be forced by the 500-unit test. With at
// least four moves in freefall, the last prior airborne slide movement
// uses the same heading too. Including that move puts the prior poll in
// one of the boxes 5..15. They have no possible floor near enough.
// Thus there must be no compulsory prior poll: switch on update 31.
void backwardFree(int q){
    Step p{broad.x,{-1958,-1939},broad.z};
    for(int k=0;k<15;k++){
        I dx=fcomp(broad,k,true),dz=fcomp(broad,k,false);
        for(int j=0;j<(k?4:q);j++){
            pre(p,30,50);pre(p,150,50);
            p.x=p.x-dx;p.z=p.z-dz;
            // At age 31, at least 27 complete post-bounce steps have
            // reduced the largest rebound of +37.5 to at most -70.5.
            p.y=p.y+I(17.622f,18.753f);
        }
        if(k<3){
            for(int i=int(p.x.l);i<=int(p.x.h);i++)for(int j=int(p.z.l);j<=int(p.z.h);j++){
                float h,H;
                int t=floorAt(i,p.y.l,j,h),u=floorAt(i,p.y.h,j,H);
                assert(t&&t==u&&h==H&&p.y.h-h<=500);
            }
        }
        if(k>=4){
            Step check=p;check.y=check.y+I(-501,80);
            assert(supports(check,false).empty());
        }
        unpoll(p);
    }
}
// Landing-quarter number t on the air timer. Maximize X, starting at
// the easternmost point, independent of Z and floor restrictions.
// Accumulate only ordinary velocity contributions plus rounding slack.
// Any positive deficit must be made up by net eastward wall pushes.
double deficit(Goal g,int t){
    int T=(t+3)/4-g.age,n=30-g.age;
    assert(T>n&&T-n>=9&&T-n<=15);
    int a=g.a<0?g.a+65536:g.a;
    assert(a>=28000&&a<36000); // a single unwrapped yaw range here
    double x=double(g.x)+1;
    for(int j=1;j<=T;j++){
        int i=min(n,j);
        int low=max(a-16-513*i,65536+broad.low-513*(n-i));
        int high=min(a+16+513*i,65536+broad.high+513*(n-i));
        I s=lift::clip(I(g.s)+I(-.125f-2.86f*j,.125f+.16f*j),
                       broad.speed+I(-.16f*(T-j),2.86f*(T-j)));
        assert(s.l>100&&s.l<=s.h&&low<=high);
        I vx=empty;
        for(int d=low&~15;d<=high;d+=16){
            I v=s*sn(d);
            if(j>n)v=v+I(-10,10)*sn(d+16384);
            vx=hull(vx,v);
        }
        x+=(j<T?4:1+(t-1)%4)*(.25*vx.h+.002);
    }
    return 1489.-x;
}
void check(const string& dir,const char* logpath){
    auto rows=centers(dir,logpath);
    ifstream in(dir+"/late1541.csv");string line;
    assert(in&&getline(in,line));
    int n=0;
    puts("id,first_q,earliest_update,earliest_q,latest_update,latest_q,min_east_correction");
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream ss(line);
        int id,f,age,q,u,p,a,r,t,v,count;float d,l,h;
        assert(ss>>id>>f>>age>>q>>d>>l>>h>>u>>p>>a>>r>>t>>v>>count);
        auto g=rows.at(id-1);
        assert(f==g.f&&age==g.age);
        auto flight=times(g,{-1958,-1940},liftFor(age,{d,75}));
        assert(flight.lo==4*(a-1)+r&&flight.hi==4*(t-1)+v&&count==flight.n);
        double best=1e6;
        for(int k=flight.lo;k<=flight.hi;k++){
            best=min(best,deficit(g,k));n++;
        }
        printf("%d,%d,%d,%d,%d,%d,%.3f\n",id,q,a,r,t,v,floor(best*1000)/1000);
    }
    assert(n==987);
}}
int main(int argc,char**argv){
    assert(argc==3);setup();
    late::preceding(late::fcomp(late::broad,0,true),late::fcomp(late::broad,0,false));
    for(int q=1;q<=4;q++)late::backwardFree(q);
    late::check(argv[1],argv[2]);
}
