// Independent goals for western returns from archived starts. The ground
// model stops on the first drop or unsupported collision. Check candidates
// against JP pads before calling them reachable.
#define main rory_approach_main
#include "rory_approach.cpp"
#undef main
#include "pair1198.h"

// Same flat final walking update as inputs(). Some rear contacts assign
// the same yaw to many walks; discard only identical post-walk states.
vector<Seed> rear(bool bend){
    vector<Seed> out;
    ifstream p(bend?"../west1509/bends":"../west1509/seeds"),a("../joint3603/angles");
    vector<Stick> sticks;
    Stick u;
    while(a>>u.a>>u.x>>u.y)sticks.push_back(u);
    assert(sticks.size()==7784);
    Prefix b;
    M &m=b.m;
    while(p>>b.i>>b.t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>b.cam){
        bool seen[4097]={};
        set<tuple<float,float,int,int>> poses;
        for(auto v:sticks){
            int k=clamp(int(s16(v.a+b.cam-m.a)),-2048,2048);
            if(seen[k+2048])continue;
            seen[k+2048]=true;
            M q=m;
            q.a=s16(m.a+k);
            q.s=(m.s+1.1f)-1.f;
            Track z;
            int hit=frame(q,z);
            if((hit!=0 && hit!=-3) || ts[q.f].y<.9998477f)continue;
            if(hit==-3 && abs(int(s16(ts[z.last].ang-q.a)))<0x71c8)
                q.a=s16(ts[z.last].ang+32768);
            if(!poses.emplace(q.x,q.z,q.a,q.f).second)continue;
            out.push_back({(bend?100000:10000)+b.i,(v.x+128)*256+v.y+128,b.t+1,q});
        }
    }
    assert(p.eof() && out.size());
    return out;
}
int main(int argc,char** argv) {
    init();
    const bool allDrops=argc>1 && string(argv[argc-1])=="--all-drops";
    const bool joins=argc>1 && string(argv[argc-1])=="--handoff";
    if(allDrops || joins)--argc;
    assert(argc==1 || (argc==2 && (string(argv[1])=="rear" || string(argv[1])=="bend")));
    const auto all=argc==1?inputs():rear(string(argv[1])=="bend");
    cerr<<"screen "<<all.size()<<"\n";
    int stops=0, drops=0, pairs=0, hits=0, west=0, fast=0, after=0, twice=0, turns=0;
    #pragma omp parallel reduction(+:stops,drops,pairs,hits,west,fast,after,twice,turns)
    {
        ostringstream log;
        log<<setprecision(11);
        #pragma omp for schedule(dynamic,64)
        for(int j=0;j<(int)all.size();++j){
            const Seed &b=all[j];
            M m=b.m;
            int pass=0,prev=0,via=0,last=0;
            M start{}; int turnAt=0;
            string path;
            bool pair=false,visit=false;
            for(int t=b.t+1;t<=3795 && fabsf(m.s)>=220;t++){
                Pair obs;
                int w=frame(m,obs);
                if(joins && via && last==1037 && (w==1189 || w==1190)){
                    log<<b.batch<<" "<<b.id<<" "<<turnAt<<" "<<start.x<<" "<<start.z
                       <<" "<<start.s<<" "<<start.a<<" "<<t<<" "<<w<<" "<<m.s<<" "<<m.a<<"\n";
                }
                if(w>0){start=m;turnAt=t;}
                if(w>0){last=w;if(w==1184){via++;turns++;}}
                if(w>0 && via){if(!path.empty())path+="/";path+=to_string(w);}
                if(obs.pair && !pair){pair=true;++pairs;}
                if(w< -1 && !obs.pair){++stops;break;}
                if(m.f==1509 && prev!=1509)++pass;
                prev=m.f;
                if(m.f==1509 && !visit){visit=true;++hits;}
                if(m.f==1509 && m.s*sn(m.a)<0){
                    ++west;
                    fast+=fabsf(m.s)>=306;
                    after+=via>0;
                    twice+=via>0 && pass>1;
                }
                if(!joins && (allDrops ? (via && w==-1) : obs.pair || ((w==-1 || m.s*sn(m.a)<0) && (m.f==1509 || (m.x>650 && m.x<1490 && m.z< -5300 && m.z> -5900))))){
                    log<<b.batch<<" "<<b.id<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s
                       <<" "<<m.a<<" "<<m.f<<" "<<w<<" "<<last<<" "<<pass<<" "<<via<<" "
                       <<obs.pair<<" "<<m.s*sn(m.a)<<" "<<m.s*cs(m.a)<<" "<<(via?path:"-")<<"\n";
                }
                if(w<0){if(w==-1)++drops;else ++stops;break;}
            }
            if(log.tellp()>500000){
                #pragma omp critical
                cout<<log.str();
                log.str("");log.clear();
            }
        }
        #pragma omp critical
        cout<<log.str();
    }
    cerr<<"rows "<<all.size()<<" stops "<<stops<<" drops "<<drops<<" pair "<<pairs<<" floor1509 "<<hits<<"\n";
    cerr<<"1184 turns "<<turns<<" west 1509 updates "<<west<<" fast "<<fast<<" after1184 "<<after<<" revisit after1184 "<<twice<<"\n";
}
