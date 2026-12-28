// Reuse the local flight and first ground step. Unlike arch_edge.cpp,
// do not require a low-numbered rail or a landing over a live floor.
#define main archived_edge_main
#include "arch_edge.cpp"
#undef main
struct Pick {
    float speed;
    int ia,t,ib,rel,ground,age,q,dest;
};
int main(int argc,char **argv){
    if(argc!=3 && argc!=4){
        cerr<<"usage: relaunch_jp <arch launches> <trials per row> [extra]\n";
        return 2;
    }
    init();
    auto rows=readall(argv[1]);
    int budget=atoi(argv[2]);
    if(rows.empty()||budget<=0) return 2;
    int launched=0;
    long long attempts=0, landed=0, left=0;
    vector<string> report(rows.size());
    #pragma omp parallel for schedule(dynamic,1) reduction(+:attempts,landed,left,launched)
    for(int j=0;j<(int)rows.size();j++){
        auto &u=rows[j];
        if(u.a.m.s<190)continue;
        launched++;
        mt19937 gen(17393+j);
        map<tuple<int,int,int>,Pick> picks;
        for(int k=0;k<budget;++k){
            int a=gen()%65536,t=1+gen()%34,b=gen()%65536;
            if(k%4==0){a=gen()%24000; b=gen()%24000;}
            if(k%4==1){a=gen()%24000+40000;b=gen()%20000-10000;}
            if(k%4==2){a=gen()%10000+23000; t=2+gen()%13; b=gen()%12000+9000;}
            // Second pass near the outer rails and the 1481 wall overlap.
            if(argc>3){
                if(k%3==0){a=22500+gen()%7000;t=18+gen()%12;b=gen()%18000-9000;}
                if(k%3==1){a=40000+gen()%9000;t=8+gen()%10;b=gen()%15000+3000;}
                if(k%3==2){a=48000+gen()%20000;t=1+gen()%10;b=gen()%7000+8000;}
            }
            Air f=u.a;
            int rc=0;
            ++attempts;
            while(f.n<75){
                rc=f.update(f.n<t?a:b);
                if(rc==1){f.vy=min(37.5f,f.vy+2); continue;}
                if(rc)break;
            }
            if(rc!=-3||f.m.s<190||f.m.f==1652||f.m.f==1653)continue;
            ++landed;
            for(int rel:{0,16384,-16384,8192,-8192,32768}){
                M off=f.m;
                int q;
                if(slide(off,rel,q)!=1||off.s<=200)continue;
                ++left;
                auto &p=picks[{f.m.f,off.f,q}];
                if(p.speed<off.s)p={off.s,a,t,b,rel,f.m.f,f.n,q,off.f};
            }
        }
        ostringstream out;
        for(auto &[key,p]:picks)
            out<<u.n<<" "<<u.x<<" "<<u.y<<" "<<p.ia<<" "<<p.t<<" "<<p.ib<<" "
               <<p.rel<<" "<<p.ground<<" "<<p.age<<" "<<p.q<<" "<<p.dest<<" "
               <<setprecision(10)<<p.speed<<'\n';
        report[j]=out.str();
    }
    cerr<<"launches "<<launched<<" plans "<<attempts<<" landings "<<landed
        <<" modeled relaunch controls "<<left<<'\n';
    for(const auto &r:report)cout<<r;
}
