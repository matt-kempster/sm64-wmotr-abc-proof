// Joint early-flight and final walk screen. Inputs from sweep1184.py.
// The final walking update is the flat projection of west1509.cpp.
// Check selected movements in the JP replay before reporting reachability.
#define main old_rory_survey
#include "rory_approach.cpp"
#undef main
#include "pair1198.h"

struct Choice {
    string kind;
    float value=1e10f;
    int t=0,last=0;
    M m{};
    Stick pad{};
    void consider(float v,const char *name,int n,int w,const M& now,const Stick& input){
        if(v>=value)return;
        kind=name;value=v;t=n;last=w;m=now;pad=input;
    }
    void print(const Prefix& b){
        if(!t)return;
        cout<<kind<<" "<<value<<" "<<b.i<<" "<<pad.x<<" "<<pad.y<<" "<<t<<" "<<last<<" "
            <<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "
            <<sn(m.a)*m.s<<" "<<cs(m.a)*m.s<<" "<<b.t<<"\n";
    }
};
int main(int argc,char**argv){
    init();
    string input=argc>1?argv[1]:"../sweep1184/seeds";
    ifstream p(input),a("../joint3603/angles");
    vector<Prefix> rows;
    vector<Stick> sticks;
    Prefix b;
    M &m=b.m;
    while(p>>b.i>>b.t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>b.cam)rows.push_back(b);
    Stick v;
    while(a>>v.a>>v.x>>v.y)sticks.push_back(v);
    assert(p.eof() && rows.size() && sticks.size()==7784);
    cout<<setprecision(12);
    long long counts[14]={};
    #pragma omp parallel for schedule(dynamic,8) reduction(+:counts[:14])
    for(int i=0;i<int(rows.size());++i){
        const auto &b=rows[i];
        const auto &s=b.m;
        bool seen[4097]={};
        set<tuple<float,float,int,int>> positions;
        Choice best[13];
        for(const auto &u:sticks){
            int k=clamp(int(s16(u.a+b.cam-s.a)),-2048,2048);
            if(seen[k+2048])continue;
            seen[k+2048]=true;
            ++counts[0];
            M q=s;
            q.a=s16(s.a+k);
            q.s=(s.s+1.1f)-1.f;
            Track z;
            int hit=frame(q,z);
            if((hit!=0 && hit!=-3)||ts[q.f].y<.9998477f)continue;
            if(hit==-3 && abs(int(s16(ts[z.last].ang-q.a)))<0x71c8)
                q.a=s16(ts[z.last].ang+32768);
            if(!positions.emplace(q.x,q.z,q.a,q.f).second)continue;
            ++counts[1];
            int last=0,via=0;
            bool found=false;
            for(int n=b.t+2;n<=3795 && fabsf(q.s)>=255;n++){
                Pair obs;
                int w=frame(q,obs);
                float speed=fabsf(q.s),vx=sn(q.a)*q.s;
                if(obs.pair){
                    counts[2]++;
                    best[0].consider(-speed,"pair",n,last,q,u);
                }
                if(w< -1){counts[3]++;break;}
                if(w>0){
                    last=w;
                    if(w==1184){
                        if(!via)++counts[4];
                        ++via;
                        best[1].consider(-speed,"1184",n,w,q,u);
                        if(vx<0){
                            ++counts[5];
                            best[2].consider(-speed,"1184west",n,w,q,u);
                        }
                    }
                }
                if(via){
                    const float d=hypotf(q.x-1221.522f,q.z+5667.026f);
                    if(w==-1){
                        ++counts[6];
                        best[3].consider(-speed,"drop",n,last,q,u);
                        if(speed>=306)++counts[7];
                        if(q.x>650 && q.x<1490 && q.z< -5300 && q.z> -5900){
                            ++counts[8];
                            best[4].consider(-speed,"local",n,last,q,u);
                        }
                    }
                    if(q.f==1509 && vx<0){
                        ++counts[9];
                        best[5].consider(-speed,"west",n,last,q,u);
                        best[6].consider(d,"close",n,last,q,u);
                        if(speed>=306)++counts[10];
                    }
                    if(q.f==1509 && speed>=316)
                        best[7].consider(d,"east",n,last,q,u);
                    if(w==1189 || w==1190){
                        ++counts[11];
                        best[8].consider(-speed,"last",n,last,q,u);
                    }
                    if(vx<0 && speed>=306)
                        best[9].consider(d,"near",n,last,q,u);
                    if(q.f==1509 && !found){
                        ++counts[12];
                        found=true;
                    }
                    if(q.f==1509 && vx<0 && speed>=275)
                        best[10].consider(d,"west275",n,last,q,u);
                }else if(q.f==1509 && vx<0){
                    counts[13]++;
                    best[11].consider(-speed,"skip",n,last,q,u);
                }
                if(w==-1)break;
            }
        }
        #pragma omp critical
        for(auto &c:best)c.print(b);
    }
    cerr<<"prefixes "<<rows.size()<<"\n";
    for(auto v:counts)cerr<<v<<" ";
    cerr<<"\n";
}
