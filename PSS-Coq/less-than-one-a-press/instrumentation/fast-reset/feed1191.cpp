// Static JP ground searches. See feed1191.md. Compile with -ffp-contract=off.
#include "pair1198.h"

struct Start {
    int x, z, yaw;
    vector<int> walls;
};
constexpr float late = 316.6427001953125f;
constexpr float west = 1852.3585205078125f, north = -5645.94482421875f;

// Turn on the first movement and then every three movements. Intermediate
// pushes may occur if they do not change the heading. The direct branch
// continues through the paired drop four movements after 1189.
void run(const Start& s, bool direct, int delay, ostream* results=nullptr) {
    const int turns=s.walls.size(), last=1+3*(turns-1), count=last+(direct?4:0);
    float velocity=((turns%2==int(direct))?-1:1)*(late-delay+last-(direct?1:0));
    int trials=0, matched=0, hits=0;
    double best=1e20;
    M start{}, pose{}, end{};
    for(int i=direct?-180:-330;i<=(direct?180:330);++i)
    for(int j=direct?-400:-330;j<=(direct?400:330);++j){
        float x=s.x+i, z=s.z+j, y=-1000;
        int f=floorAt(x,y,z,y);
        if(!f || y<(direct?-3000:-3200) || y>-1750)continue;
        M m{x,y,z,velocity,s.yaw,f}, b=m, correction{};
        trials++;
        for(int t=1;t<=count;t++){
            Pair obs;
            int w=frame(m,obs);
            if(t==count && direct){
                if(!obs.pair || w!=-1 || m.s<=0 || m.x<919)break;
                assert(m.a==-14322 && m.s==late-5);
            }else{
                int expected=t<=last && t%3==1 ? s.walls[(t-1)/3] : 0;
                if(w!=expected)break;
                if(t==last)matched++;
            }
            if(t==last-(direct?1:0)){
                assert(m.a==-7328 && m.s==-late+delay);
                correction=m;
            }
            if(t!=count)continue;
            hits++;
            if(results){
                *results<<3678-count<<" "<<b.x<<" "<<b.y<<" "<<b.z<<" "<<b.f
                        <<" "<<s.yaw<<" "<<m.x<<" "<<m.z<<"\n";
            }
            // Rank repeats by distance to the earlier correction, and
            // direct exits by distance to an interior point of the launch strip.
            double d=direct ? hypot(m.x-919.2,m.z+5599.3) : hypot(m.x-west,m.z-north);
            if(d<best)best=d,start=b,pose=correction,end=m;
        }
    }
    printf("%s %d first %d starts %d matches %d hits %d",direct?"direct":"repeat",
        delay,s.walls.front(),trials,matched,hits);
    if(hits){
        printf(" best %.6f start",best);start.print();
        printf(" correction");pose.print();
        if(direct){printf(" drop");end.print();}
    }
    puts("");
}

// At one exact yaw, try the radius-50 departure surface at 1/8 Z spacing.
// These are supplied departures. The separate grid above must turn on 1186.
void speeds(){
    auto &u=ts[1186];
    for(int velocity=314;velocity<=340;velocity++){
        int n=0,match=0,pairs=0,hits=0;
        float low=0,high=0;
        for(int i=-4813*8;i<=-4043*8;i++){
            float z=i/8.f,x=(50-u.o-u.z*z)/u.x,y=-1700;
            int f=floorAt(x,y,z,y);
            if(!f||!u.inside(x,y+60,z))continue;
            M m{x,y,z,velocity+.6427001953125f,-20696,f};
            n++;
            int turns=0;
            for(int k=1;k<=15;k++){
                Pair obs;
                int w=frame(m,obs);
                if(obs.pair){
                    pairs++;
                    if(turns==2&&w==-1&&m.x>=919&&m.s>0){
                        if(!hits)low=z;
                        high=z;hits++;
                    }
                    break;
                }
                if(!w)continue;
                if(turns>=2 || w!=(turns?1189:1041))break;
                if(w==1041)assert(m.a==-7328);
                if(w==1189)match++;
                turns++;
            }
        }
        printf("speed %d n%d 1189:%d pair%d hits%d range %.3f..%.3f\n",
               velocity,n,match,pairs,hits,low,high);
    }
}

int main(int argc,char** argv){
    init();
    for(int delay:{7,0}){
        run({1980,-2890,-13810,{890,1050,890,1048,1183,1049,1186,1041,1189,1037,1191,1037,1190,1037}},false,delay);
        run({2100,-4490,-12366,{1186,1041,1189,1037,1191,1037,1190,1037}},false,delay);
        run({1900,-5450,-14978,{1188,1042,1191,1037,1190,1037}},false,delay);
    }
    speeds();
    ofstream rows;
    if(argc==2){rows.open(argv[1]);assert(rows);rows<<setprecision(9);}
    const vector<Start> routes={
        {2050,-4530,-11420,{1186,1041,1189}},
        {1620,-4100,-20148,{1044,1186,1041,1189}},
        {1620,-4100,-20148,{1049,1186,1041,1189}},
        {2050,-3650,-12620,{1183,1044,1186,1041,1189}},
        {2050,-3650,-12620,{1183,1049,1186,1041,1189}},
        {1620,-3320,-20026,{1048,1183,1044,1186,1041,1189}},
        {2050,-3000,-12742,{890,1048,1183,1044,1186,1041,1189}},
        {1620,-2650,-19904,{1050,890,1048,1183,1044,1186,1041,1189}},
        {2050,-2430,-12864,{890,1050,890,1048,1183,1044,1186,1041,1189}}
    };
    for(auto& route:routes)run(route,true,0,argc==2?&rows:nullptr);
    if(argc==2){rows.close();assert(rows);}
}
