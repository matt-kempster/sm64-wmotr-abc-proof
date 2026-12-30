#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use assertions and ordinary floating point."
#endif
#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
#include "back1585.h"

namespace via {
struct Schedule{
    float x,z,s;
    int a,d;
    array<int,48> angles;
};

struct Counts{
    int tries=0,clear=0,n=0,fast=0;
    float vmax=0,zmin=8192,zmax=-8192;
    double high=0,turn=0,walls=0;
    int survivors=0,minYaw=32768,maxYaw=-32769,openTimer=0;
    void update(M m,double cap,double limit,int moves){
        double w=back1585_cap(m.z,m.s,m.a,moves);
        walls=max(walls,w);survivors+=w>=5687.2685546875;
        n++;fast+=m.s>247.5f;
        minYaw=min(minYaw,m.a);maxYaw=max(maxYaw,m.a);
        openTimer+=m.z< -1689 || (m.s>247.5f && (m.s>250.125f||m.a< -16384||m.a> -4150));
        vmax=max(vmax,m.s);zmin=min(zmin,m.z);zmax=max(zmax,m.z);
        high=max(high,cap);turn=max(turn,limit);
    }
    void merge(const Counts& r){
        tries+=r.tries;clear+=r.clear;n+=r.n;fast+=r.fast;
        vmax=max(vmax,r.vmax);zmin=min(zmin,r.zmin);zmax=max(zmax,r.zmax);
        walls=max(walls,r.walls);survivors+=r.survivors;
        openTimer+=r.openTimer;minYaw=min(minYaw,r.minYaw);maxYaw=max(maxYaw,r.maxYaw);
        high=max(high,r.high);turn=max(turn,r.turn);
    }
    static void heading(FILE* fp){
        fprintf(fp,"xlo,xhi,zlo,zhi,tests,clear_1220,rebound_1585,above_247_5,max_speed,min_Z,max_Z,best_Z_upper,best_turn_Z_upper,best_wall_Z_upper,wall_survivors,min_yaw,max_yaw,open_timer\n");
    }
    void print(FILE* fp,int k)const{
        int xl=k<4?1456:1512,xh=k<4?1512:1608,zl=-1913+96*(k%4),zh=zl+96;
        if(k==8)fprintf(fp,"all,,,,");
        else fprintf(fp,"%d,%d,%d,%d,",xl,xh,zl,zh);
        fprintf(fp,"%d,%d,%d,%d,",tries,clear,n,fast);
        if(n)fprintf(fp,"%.9g,%.9g,%.9g,%.3f,%.3f,%.3f,%d,%d,%d,%d\n",vmax,zmin,zmax,ceil(high*1000)/1000,ceil(turn*1000)/1000,ceil(walls*1000)/1000,survivors,minYaw,maxYaw,openTimer);
        else fprintf(fp,",,,,,,0,,,0\n");
    }
};
struct Trial{
    Schedule controls;
    M start;
    Exit e;
    Air rebound;
    int moves;
    double optimistic,withTurn;
};
bool run(Schedule p,Trial& out,Counts *stats=nullptr){
    if(stats)stats->tries++;
    Entry first{};
    if(!startPoint(1220,p.x,p.z,first)||!first.airClear)return false;
    if(stats)stats->clear++;
    first.input.a=p.a;
    first.input.s=p.s;
    Exit exit;
    Contacts c;
    if(!roll(first,slide303(first.input,p.d,1.f),c,exit))return false;
    Air a{exit.end};
    for(int r:p.angles){
        int u=a.test(r);
        if(u==1)continue;
        if(u!=2||a.m.f!=1585)return false;
        assert(a.bounce==a.t&&a.vy==37.5f&&a.m.s>135);
        float y=a.m.y,v=a.vy;
        double cap=a.m.z,turn=cap;
        int j=0;
        for(int k=1;k<=40;k++){
            for(int q=0;q<4;q++)y+=v*.25f;
            v=max(-75.f,v-4);
            if(y< -4424)break;
            cap+=double(a.m.s)+.16*k+10.02;
            // The absolute facing cannot decrease by more than 513 per update.
            // The final table index may round either way by < 16. Give the
            // side component the entire 10 along Z even in butt slide.
            int least=max(0,abs(a.m.a)-513*k-16);
            turn+=(double(a.m.s)+.16*k)*max(0.f,cs(least))+10.02;
            j=k;
        }
        assert(j<34);
        if(stats)stats->update(a.m,cap,turn,j);
        out={p,first.input,exit,a,j,cap,turn};
        return true;
    }
    return false;
}
void emit(int id,const Trial& p){
    const auto& a=p.controls;
    const auto& m=p.rebound.m;
    printf("%d,%.9g,%.9g,%.9g,%.9g,%d,%d,%d,%.9g,%d,%.9g,%.9g,%.9g,%.9g,%d,%d,%.3f",
        id,a.x,p.start.y,a.z,a.s,a.a,a.d,p.e.q,p.e.end.s,p.rebound.t,m.x,m.y,m.z,m.s,m.a,p.moves,ceil(p.optimistic*1000)/1000);
    printf(",%.3f",ceil(p.withTurn*1000)/1000);
    for(int i=0;i<p.rebound.t;i++)printf(",%d",a.angles[i]);
    puts("");
}
vector<Trial> loadTrials(const char *file){
    ifstream in(file);string row;assert(getline(in,row));
    vector<Trial> trials;
    while(getline(in,row)){
        replace(row.begin(),row.end(),',',' ');
        istringstream ss(row);
        int id,q,d1,k,d2,t,yaw,j; float y,e,xr,yr,zr,sr;double cap;
        Schedule p{};
        assert(ss>>id>>p.x>>y>>p.z>>p.s>>p.a>>p.d>>q>>e>>d1>>k>>d2>>t>>xr>>yr>>zr>>sr>>yaw>>j>>cap);
        for(int i=0;i<48;i++)p.angles[i]=i<k?d1:d2;
        Trial a;
        // The legacy local CSV included the pre-adjustment yaw.
        // Recover a matching launch by exact replay of all published outputs.
        bool matched=false;
        for(p.a=-23632;p.a<=-23201;p.a++){
            M m0{p.x,y,p.z,p.s,p.a,1220};
            if(slide303(m0,p.d,1.f).s!=e||!run(p,a))continue;
            auto& m=a.rebound.m;
            if(m.x==xr&&m.y==yr&&m.z==zr&&m.s==sr&&m.a==yaw&&a.rebound.t==t&&
               a.moves==j&&a.e.q==q&&a.e.end.s==e&&ceil(a.optimistic*1000)/1000==cap){
                matched=true;break;
            }
        }
        assert(matched);
        if(id==121914)fprintf(stderr,"trial 121914 matching yaw %d\n",p.a);
        trials.push_back(a);
    }
    stable_sort(trials.begin(),trials.end(),[](auto& a,auto& b){return a.optimistic>b.optimistic;});
    return trials;
}
Schedule change(Schedule p,mt19937& rng){
    auto pick=[&](int a,int b){return int(rng()%unsigned(b-a+1))+a;};
    int n=pick(1,3);
    for(int i=0;i<n;i++){
        int step=1<<pick(0,7);
        switch(pick(0,11)){
            case 0:p.x=clamp(p.x+step*pick(-8,8)/16.f,1456.0625f,1607.9375f);break;
            case 1:p.z=clamp(p.z+step*pick(-8,8)/16.f,-1912.9375f,-1529.0625f);break;
            case 2:p.s=clamp(p.s+step*pick(-10,16)/512.f,288.390625f,292.f);break;
            case 3:p.a=clamp(p.a+step*pick(-5,5),-23632,-23201);break;
            case 4:p.d=s16(p.d+16*step*pick(-8,8));break;
            default:{
                int j=pick(0,40),k=min(41,j+pick(1,1<<pick(0,5)));
                int v=16*step*pick(-8,8);
                for(;j<k;j++)p.angles[j]=s16(p.angles[j]+v);
            }
        }
    }
    return p;
}
}

// Continue from a consumed bounce without resetting the airborne timer.
// As soon as freefall is forced, freeze facing. Stop on a freefall wall.
namespace via{
int tail(Air& a,int first,int second,int split,int last,int& fall){
    fall=0;
    for(int j=1;j<=34;j++){
        auto &[x,y,z,s,yaw,f]=a.m;
        if(!fall){
            int ret=a.test(j<=split?first:second);
            if(ret==1){if(y< -4424)return 0; if(y< -4370)return 1;continue;}
            if(ret!=3)return ret;
            fall=a.t;
        }else{
            a.t++;
            if(wall(x,y+60,z,50,0)||wall(x,y+30,z,24,0))return -5;
        }
        float h;
        if(!floorAt(x,y,z,h)||y<=h)return -6;
        s-=.35f;s+=cs(last)*1.5f;s-=1.f;
        float side=sn(last)*10;
        float vx=s*sn(yaw)+side*sn(yaw+16384),vz=s*cs(yaw)+side*cs(yaw+16384);
        for(int q=1;q<=4;q++){
            x+=vx*.25f;y+=a.vy*.25f;z+=vz*.25f;
            if(wall(x,y+150,z,50,q)||wall(x,y+30,z,50,q))return -7;
            f=floorAt(x,y,z,h);
            if(!f||y<=h||y+160.f>=ceiling(x,z,h))return -8;
        }
        a.vy=max(-75.f,a.vy-4);
        if(y< -4424)return 0;
        if(y< -4370)return 1;
    }
    return -9;
}
void continuations(const vector<Trial>& best){
    int tested=0,through=0,hit=0;
    double high=-1e6;
    for(int i=0;i<(int)best.size();i++)
        for(int first=8192;first<=16384;first+=1024)
        for(int second=0;second<=12288;second+=2048)
        for(int cut=5;cut<=17;cut++)
        for(int last=-4096;last<=4096;last+=2048){
            tested++;
            Air a=best[i].rebound; int fall=0;
            if(tail(a,first,second,cut,last,fall)!=1)continue;
            through++;
            hit+=abs(a.m.x+6385)<=82.7314453125&&abs(a.m.z-5770)<=82.7314453125;
            if(a.m.z>high){
                high=a.m.z;
                fprintf(stderr,"record #%d %d %d %d %d freefall %d final %d",i,first,cut,second,last,fall,a.t);
                a.m.print(stderr);
                fputc(10,stderr);
            }
        }
    fprintf(stderr,"%d tails %d passes in Y %d cuboid hits\n",tested,through,hit);
}
}
#ifndef PSS_VIA1220_LIBRARY
int main(int argc,char**argv){
    using namespace via;
    assert(argc==5);setup();indexCeilings();
    auto seeds=loadTrials(argv[1]);
    int n=atoi(argv[2]),rounds=atoi(argv[3]);
    assert(n>0&&n<=int(seeds.size())&&rounds>0);
    vector<Trial> best(n);
    int64_t landed=0;
    for(int j=16;j<=32768;j+=16)assert(cs(j)<=cs(j-16)&&cs(-j)<=cs(j-16));
    Trial bestTurn{};bestTurn.withTurn=-1e6;
    int maxSeed=-1;
    vector<Trial> top(n);
    vector<array<Counts,8>> bySeed(n);
    #pragma omp parallel for schedule(dynamic,1) num_threads(2) reduction(+:landed)
    for(int i=0;i<n;i++){
        mt19937 rng(1585+i);
        Trial cur=seeds[i];
        best[i]=top[i]=cur;
        for(int j=0;j<rounds;j++){
            Trial next;
            auto p=change(cur.controls,rng);
            int k=(p.x>=1512?4:0)+int((p.z+1913)/96);
            assert(k>=0&&k<8);
            if(!run(p,next,&bySeed[i][k]))continue;
            ++landed;
            double temp=.001+3.*(rounds-j)/rounds;
            if(next.optimistic>=cur.optimistic||exp((next.optimistic-cur.optimistic)/temp)>rng()/4294967296.)cur=next;
            if(cur.optimistic>best[i].optimistic)best[i]=cur;
            if(next.withTurn>top[i].withTurn)top[i]=next;
        }
    }
    FILE* fp=fopen(argv[4],"w");assert(fp);
    Counts::heading(fp);
    Counts all;
    for(int k=0;k<8;k++){
        Counts c;
        for(auto& b:bySeed)c.merge(b[k]);
        c.print(fp,k);all.merge(c);
    }
    all.print(fp,8);all.print(stderr,8);
    fclose(fp);
    printf("seed,x,y,z,speed,yaw,ground_dir,exit_q,exit_speed,bounce_t,bounce_x,bounce_y,bounce_z,bounce_speed,bounce_yaw,max_late_moves,forward_Z_upper_no_push,turn_Z_upper_no_push");
    for(int j=1;j<=40;j++)printf(",a%d",j);
    puts("");
    int hits=0;double maximum=-1e6;
    for(int i=0;i<n;i++){emit(i,best[i]);maximum=max(maximum,best[i].optimistic);hits+=best[i].optimistic>=5687.2685546875;}
    for(int i=0;i<n;i++)if(top[i].withTurn>bestTurn.withTurn){bestTurn=top[i];maxSeed=i;}
    fprintf(stderr,"best turn-aware cap %.3f at seed %d\n",ceil(bestTurn.withTurn*1000)/1000,maxSeed);
    emit(-1-maxSeed,bestTurn);
    best.push_back(bestTurn);
    continuations(best);
    fprintf(stderr,"%d tries, %lld rebounds including repeats, %d seeds reach Z budget. Max upper %.3f\n",n*rounds,(long long)landed,hits,ceil(maximum*1000)/1000);
}
#endif
