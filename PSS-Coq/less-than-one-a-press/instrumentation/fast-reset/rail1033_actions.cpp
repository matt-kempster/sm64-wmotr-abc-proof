// Backward action windows from nim's rail. The only inputs are the
// recorded return archive and the ordinary continuation in return_bank.h.
#define RAIL1033_GROUND_LIBRARY
#include "rail1033_ground.cpp"

namespace actions1033 {
using Rail=ground1033::Exit;
constexpr int N=128, floorY=-5000, goal=302000;
constexpr int width[2]={0,1536};
constexpr int gain[2]={1800,2650};
struct Score {
    int passed=0,highest=0,n=0,sample=0,id=0,above=0;
    string src;
    M m{};
    void add(const Record& row,M p,int t,int moves,int ceiling,int extra){
        passed++;
        above+=ceiling+extra>=goal;
        if(ceiling>highest){
            highest=ceiling;m=p;n=moves;sample=t;id=row.id;src=row.src;
        }
    }
};
struct Family {
    const char* name;
    int vy,g,up;
    bool bounce,timer;
    int most[1-floorY]{};
    Score score[2];
    // For a leg ending on any quarter, take the most favourable
    // displacement, grant the floor snap and previous-floor fallback.
    static double high(double v){return max(v,v/4)+100;}
    void make(){
        auto admit=[&](int n,double rise){
            if((g==2||timer)&&n<31)return;
            int y=int(floor(-2358-up-rise));
            if(y> -563)return;
            assert(y>=floorY&&n<N);
            most[y-floorY]=max(most[y-floorY],n);
        };
        double y=0,v=vy;
        for(int f=1;f<=N;f++){
            double ymax=y+high(v);
            y+=v;v=max(v-g,-75.);
            if(!bounce){admit(f,ymax);continue;}
            if(v>=0)continue;
            // Post-gravity velocity after the first landing.
            double r=-v/2,b=ymax;
            for(int n=1;n<=N;n++){
                // Slide kick resets its timer on the first rebound.
                // Re-entering freefall then needs 31 more movements.
                if(n>=31)admit(n+f,b+high(r));
                b+=r;r=max(r-g,-75.);
            }
        }
        for(int i=1;i<=-floorY;i++)most[i]=max(most[i],most[i-1]);
    }
};
Family branch[]={
    {"freefall",0,4,238,false,false},
    {"jump-kick",20,4,238,false,false},
    {"rollout",30,4,238,false,false},
    {"slide-kick",12,2,80,false,false},
    {"slide-kick+bounce",12,2,80,true,false},
    {"butt->freefall",0,4,238,false,true}
};

void survey(const char *where){
    using ground1033::cost;
    init();filesystem::current_path(where);
    Rail rail;rail.setup();
    const auto& t=ts[1033];
    assert(t.y>=.2923717f&&t.y<.9998477f&&t.y<.9848077f);
    double z=1;
    for(int yaw=Rail::lo-1536;yaw<=Rail::hi+1536;yaw++){
        assert(abs(int(s16(t.ang-yaw)))<16384);
        if(yaw>=Rail::lo&&yaw<=Rail::hi)z=min(z,double(cs(yaw)));
    }
    // 0.035 covers the optional lateral speed divided by 290.
    // A positive Z component reduces the 1033 slope contribution.
    assert(z>=.19&&(z-.035-.051)/1.01>.100);
    assert(.175+1.645-1.737*.100+.010+.030<gain[0]*.001);
    // Also certify the reported scalar ceilings in slower branches.
    // Below 230, even adding 10 sideways and 2.4 grade is harmless.
    assert((z-.044-.051)/1.01>.090);
    assert(.220+1.645-1.737*.090+.013+.030<gain[0]*.001);
    // Two ordinary legs cannot last N movements, even granting each
    // +37.5 initial vertical speed and only 2 gravity.
    assert(-325-75*N+2*(3220.5+156.25)<-2358);
    printf("Rail yaw %d normal Y %.9f, downhill at all %d widened landing headings, min cos on central band %.9f\n",
           t.ang,t.y,4097,z);
    printf("Reverse sign margin %d\n",ground1033::reverseCheck());
    for(auto& b:branch)b.make();
    cost.resize(N);
    for(int n=1;n<N;n++)for(int k=0;k<=min(32768,513*n);k++){
        int u=ground1033::boost(n,k)-1347*n;
        if(n>1&&k<int(cost[n-1].size()))assert(u>=cost[n-1][k]);
        cost[n].push_back(u);
    }
    auto records=readStarts();assert(records.size()==402571);
    int count=0,neg=0;
    for(const auto& row:records){
        M m=row.m;
        for(int j=row.t+1;j<=3795&&abs(m.s)>=240;j++){
            if(frame(m)<0)break;
            count++;
            assert(m.y+238< -325&&239<=abs(m.s)&&abs(m.s)<=401);
            if(m.s<0){neg++;continue;}
            if(m.y<floorY)continue;
            int dist=abs(int(s16(m.a-Rail::center)));
            int ceiling=0;
            for(auto& b:branch){
                int n=b.most[int(floor(m.y))-floorY];
                if(n==0)continue;
                // For timer freefall the last movement cannot turn.
                // Grant all previous movements the option of steering.
                int turns=b.timer?n-1:0;
                for(int i=0;i<2;i++){
                    int k=max(0,dist-1024-width[i]);
                    if(k>513*turns)continue;
                    if(!ceiling){
                        // A single optional launch slide grants up to
                        // 512 turn and full downhill grade simultaneously.
                        M q=m;
                        wall(q.x,q.y+60,q.z,50,0);
                        wall(q.x,q.y+30,q.z,24,0);
                        float h;
                        int f=floorAt(q.x,q.y,q.z,h);assert(f);
                        auto &a=ts[f];
                        int grade=ground1033::milli(10.f*sqrtf(a.x*a.x+a.z*a.z));
                        ceiling=ground1033::milli(m.s)+250+grade;
                    }
                    int u=ceiling+(b.timer?cost[n-1][k]+160:n*160);
                    b.score[i].add(row,m,j,n,u,gain[i]);
                }
            }
        }
    }
    assert(count==27125855);
    printf("Endpoints %d, reverse %d. Speed ceilings in thousandths.\n",count,neg);
    puts("branch exit_radius endpoint_y_min max_moves matched landing_max exit_max open best_n archive row sample x y z speed yaw floor");
    for(auto &b:branch)for(int i=0;i<2;i++){
        auto &r=b.score[i];
        int y=floorY;
        while(y<=0&&!b.most[y-floorY])y++;
        assert(y<=0);
        printf("%s %d %d %d %d %d %d %d %d %s %d %d",b.name,width[i],y,b.most[-floorY],
               r.passed,r.highest,r.highest+gain[i],r.above,r.n,r.src.c_str(),r.id,r.sample);
        r.m.print();puts("");
        assert(r.passed>0&&r.highest>245000&&r.above==0);
    }
}
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    actions1033::survey(argv[1]);
}
