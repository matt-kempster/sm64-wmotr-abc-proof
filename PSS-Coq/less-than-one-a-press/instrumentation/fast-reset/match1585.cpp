// Target the timer and pickup together, retaining the entire input
// sequence on both sides of the 1220 departure up to the first bounce.
#define PSS_VIA1220_LIBRARY
#include "via1220.cpp"
#define PSS_BACK1585_LIBRARY
#include "back1585.cpp"
namespace joint1585 {
using via::Schedule;
using via::Trial;
struct Score {
    double gap=-1e8,z=-1e8,both=-1e8; int k=0,n=0;
};
Score aim(const Trial &t){
    auto m=t.rebound.m;
    assert(t.rebound.vy==37.5f && m.z>=-1689 && m.z<0);
    Row1585 r=floorRows[int(m.z)+1778]; assert(m.y==r.y);
    Score u;
    Bounds1585 b(m.s,abs(m.a));
    for(int k=0;k<=28;k++){
        double advance=min(4060.-r.z,b.before[k]+1.01);
        double gap=rise(k)+min(r.plane+4587,advance*456./4825+1.5)+2;
        u.gap=max(gap,u.gap);
        for(int n=k+1;n<=29;n++)if(r.mask&(1u<<n)){
            double z=m.z+b.after[k][n]+356;
            double value=min((gap-500)*4825/456,z-5653);
            if(value>u.both){u.both=value;u.k=k;u.n=n;u.z=z;}
        }
    }
    return u;
}
double goal(int i,Score u,const Trial& t){
    switch(i%4){
        case 0:return u.gap*10;
        case 1:return u.both;
        case 2:return u.both+.1*u.gap*10;
        default:return u.both+.5*t.rebound.m.a/32;
    }
}
}
int main(int argc,char **argv){
    using namespace joint1585;
    assert(argc==3); setup();indexCeilings();directions();mesh();
    ifstream in(argv[1]);string line;assert(getline(in,line));vector<Trial> starts;
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream f(line);
        int i,q,t,yaw,n;float y,v,xr,yr,zr,s;double old,turn;Schedule p{};
        assert(f>>i>>p.x>>y>>p.z>>p.s>>p.a>>p.d>>q>>v>>t>>xr>>yr>>zr>>s>>yaw>>n>>old>>turn);
        assert(t==40);for(int j=0;j<t;j++)assert(f>>p.angles[j]);
        Trial a;assert(via::run(p,a)&&a.rebound.m.x==xr&&a.rebound.m.z==zr&&a.rebound.m.s==s&&a.rebound.m.a==yaw);
        starts.push_back(a);
    }
    int rounds=atoi(argv[2]),count=starts.size();assert(count==83&&rounds>0);
    puts("seed,bounces,gap_possible,joined,max_gap,max_yaw,max_speed,best_joint_margin,best_k,best_n,best_z_cap,landing_x,landing_z,landing_speed,landing_yaw,ground_dir,bounce_y,bounce_z,bounce_speed,bounce_yaw,air_relative_inputs");
    #pragma omp parallel for ordered schedule(dynamic,1) num_threads(2)
    for(int i=0;i<count;i++){
        mt19937 rng(90123+i);
        Trial cur=starts[i],best=cur;Score top=aim(cur);
        double value=goal(i,top,cur),gap=-1e8,speed=0;
        int ok=0,joined=0,n=0,mx=-32768;
        for(int j=0;j<rounds;j++){
            auto p=via::change(cur.controls,rng);
            Trial next;
            if(!via::run(p,next))continue;
            auto m=next.rebound.m;Score u=aim(next);
            n++;ok+=u.gap>500;joined+=u.both>0;
            gap=max(gap,u.gap);mx=max(mx,m.a);speed=max(speed,double(m.s));
            if(u.both>top.both)top=u,best=next;
            double y=goal(i,u,next),temp=.002+2.*(rounds-j)/rounds;
            if(y>=value || exp((y-value)/temp)>rng()/4294967296.)cur=next,value=y;
        }
        #pragma omp ordered
        {
            auto m=best.rebound.m;auto p=best.controls;
            printf("%d,%d,%d,%d,%.6f,%d,%.9g,%.6f,%d,%d,%.6f,%.9g,%.9g,%.9g,%d,%d,%.9g,%.9g,%.9g,%d,",i,n,ok,joined,gap,mx,speed,top.both,top.k,top.n,top.z,p.x,p.z,p.s,p.a,p.d,m.y,m.z,m.s,m.a);
            for(int j=0;j<best.rebound.t;j++)printf("%s%d",j?" ":"",p.angles[j]);
            puts("");
        }
    }
}
