// Independent two-axis check of the supplied timer-31 freefall transfers.
// No position resets or yaw-changing contacts. Wall motion enters as a
// residual correction, which may be distributed between any of the moves.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use assertions, no fast-math."
#endif
#include <bits/stdc++.h>
using namespace std;
using f32=float;using s16=int16_t;
#define AVOID_UB 1
#include "trig_tables.inc.c"

struct Goal {int f,age; float x,z,s;int a;};
vector<Goal> cases(const string& src,const string& log){
    vector<Goal> v;
    string line;ifstream in(src+"/spent1541-1606.csv");
    assert(in&&getline(in,line));
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream t(line);
        Goal g;float y;assert(t>>g.f>>g.age>>g.x>>y>>g.z>>g.s>>g.a);
        v.push_back(g);
    }
    assert(v.size()==18);
    Goal jp{1601,2,4573.7958984375f,5935.4306640625f,305.363311767578125f,32573};
    v.push_back(jp);
    ifstream f(log);assert(f);bool second=false;
    while(getline(f,line)){
        if(line.rfind("trials ",0)==0){if(second)break;second=true;}
        if(second&&line.rfind("contact 1601 ",0)==0){
            Goal g;string token;istringstream t(line);
            assert(t>>token>>g.f>>g.age>>g.x>>g.z>>g.s>>g.a);
            if(g.x!=jp.x||g.z!=jp.z||g.a!=jp.a||g.s!=jp.s||g.age!=jp.age)v.push_back(g);
        }
    }
    assert(v.size()==41);
    return v;
}
double sn(int a){return gSineTable[uint16_t(a)>>4];}
double cs(int a){return gSineTable[1024+(uint16_t(a)>>4)];}
// Require W_x + k W_z >= gap k in a real-valued outer envelope.
// Score each quarter with its direction and the same speed on both axes.
// Upper bound on cumulative speed gain over r steering updates and
// F freefall updates if absolute required angle change is at least D.
double gain(int r,int F,int D){
    D=max(D,0);
    assert(D<=513*r);
    double b=max(0.,D-1.01*r)/512.;
    double radius=r*1.000001;
    return -1.349*r + 1.5*sqrt(max(0.,radius*radius-b*b))+.151*F+1.e-8;
}
double gap(Goal g,int landing,int q,double k){
    int n=30-g.age,m=landing-g.age,a=uint16_t(g.a);
    assert(28000<=a&&a<=36000&&n>=27&&m>n);
    double wall=1489.-(g.x+1.)+k*((k>=0?-2788.:-2765.)-(g.z+(k>=0?1.:-1.)));
    for(int j=1;j<=m;j++){
        int i=min(n,j);
        int low=max(a-16-513*i,41904-513*(n-i)),high=min(a+16+513*i,42335+513*(n-i));
        double lo=max(g.s-.125-2.86*j,288.390625-.16*(m-j));
        double hi=min(g.s+.125+.16*j,292.+2.86*(m-j));
        assert(low<=high&&lo>=100&&lo<=hi);
        double vel=-1.e9;
        for(int w=(low/16)*16;w<=high;w+=16){
            double forward=sn(w)+k*cs(w),side=sn(w+16384)+k*cs(w+16384);
            vel=max(vel,(forward>0?hi:lo)*forward+(j>n?10*abs(side):0));
        }
        if(vel< -1e8)return INFINITY;
        wall-=(j==m?q:4)*(.25*vel+.002*(1+abs(k)));
    }
    return wall;
}

// Fix the final yaw bin. Penalties from the earlier speed bounds can
// be carried into the freefall sum because C <= 1.
double refine(Goal g,int landing,int q,double k,int d){
    int n=30-g.age,m=landing-g.age,a=uint16_t(g.a),F=m-n;
    int L=d,H=d+15;
    if(g.s+.125+gain(n,F,max(L-a-16,a-16-H))<288.390625)return INFINITY;
    double wall=1489.-(g.x+1.)+k*(-2788.-(g.z+1.));
    // Maximum aggregate horizontal rounding, including float products.
    wall-=(4*(m-1)+q)*.002*(1+k);
    double cost=0;
    for(int j=1;j<=n;j++){
        int low=max(a-16-513*j,L-513*(n-j)),high=min(a+16+513*j,H+513*(n-j));
        if(low>high)return INFINITY;
        double best=-1.e9,relax=-1.e9,weight=2;
        for(int w=(low/16)*16;w<=high;w+=16){
            double P=sn(w)+k*cs(w);
            double lower=288.390625-gain(n-j,F,max(L-w-15,w-H));
            double l=max(g.s-.125-2.86*j,lower);
            double h=min(g.s+.125+gain(j,0,max(a-16-w-15,w-a-16)),292.+2.86*(m-j));
            if(l>h)continue;
            best=max(best,P*(P>0?h:l));
            relax=max(relax,P*lower);
            weight=min(weight,-P);
        }
        if(best< -1e8)return INFINITY;
        if(weight>0&&relax<=best+.01){
            wall-=relax;
            cost+=weight;
        }else wall-=best;
    }
    double P=sn(d)+k*cs(d),Q=sn(d+16384)+k*cs(d+16384);
    assert(P<0&&F>0);
    wall-=P*288.390625*(F-1+q*.25);
    for(int j=1;j<=F;j++){
        double demand=-(j-1)*P;
        double part=j==F?q*.25:1.;
        wall-= -1.349*demand-1.5*cost
            + 1.000001*hypot(1.5*(demand+cost),10.*Q*part);
    }
    return wall;
}
int main(int argc,char**argv){
    assert(argc==3);string src=argv[1];auto data=cases(src,argv[2]);
    ifstream in(src+"/late1541.csv");string line;
    assert(in&&getline(in,line));
    double maxnorm=0;
    for(int a=0;a<65536;a+=16){
        maxnorm=max(maxnorm,hypot(sn(a),cs(a)));
        assert(abs(sn(a))<=1.&&abs(cs(a))<=1.);
    }
    assert(maxnorm<=1.000001);
    cerr<<"max trig norm "<<setprecision(14)<<maxnorm<<"\n";
    ifstream xs(src+"/late1541free.csv");string other;assert(xs&&getline(xs,other));
    using Results=array<double,5>;
    Results least;least.fill(INFINITY);
    int count=0;
    cout<<"id,first_q,quarters,x_uncoupled,length5_8_uncoupled,x_coupled,length4_3_coupled,length32_25_coupled\n";
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream t(line);
        int id,face,age,first,p,q,u0,q0,u1,q1,num;float d,y,Y;
        assert(t>>id>>face>>age>>first>>d>>y>>Y>>p>>q>>u0>>q0>>u1>>q1>>num);
        auto g=data.at(id-1);assert(g.age==age&&g.f==face&&num==1+(u1-u0)*4+q1-q0);
        Results best;best.fill(INFINITY);
        for(int time=(u0-1)*4+q0;time<=(u1-1)*4+q1;time++){
            int u=(time+3)/4,quarter=1+(time-1)%4;count++;
            auto tighter=[&](double k){
                double v=INFINITY;
                for(int d=41904;d<=42335;d+=16)v=min(v,refine(g,u,quarter,k,d));
                assert(isfinite(v));return v;
            };
            Results b{gap(g,u,quarter,0),gap(g,u,quarter,.625)/hypot(1,.625),tighter(0),
                      tighter(.75)/1.25,tighter(25./32.)/hypot(1.,25./32.)};
            if(b.back()<least.back())cerr<<"row "<<id<<" first q"<<first<<" landing "<<u<<" q"<<quarter<<" X "<<b[0]<<" refined "<<b[2]<<" net "<<b.back()<<'\n';
            for(size_t i=0;i<b.size();i++){
                best[i]=min(best[i],b[i]);least[i]=min(least[i],b[i]);
            }
        }
        assert(getline(xs,other));
        replace(other.begin(),other.end(),',',' ');istringstream compare(other);
        int key,k,a,b,c,e;double prev;
        assert(compare>>key>>k>>a>>b>>c>>e>>prev);
        assert(key==id&&k==first&&tie(a,b,c,e)==tie(u0,q0,u1,q1));
        assert(abs(best[0]-prev)<.002);
        cout<<id<<','<<first<<','<<num;
        for(double x:best)cout<<fixed<<setprecision(3)<<','<<floor((x-1.e-6)*1000.)/1000.;
        cout<<'\n';
    }
    assert(count==987&&!getline(xs,other));
    for(double v:least)cerr<<v<<' ';
    cerr<<"\n";
}
