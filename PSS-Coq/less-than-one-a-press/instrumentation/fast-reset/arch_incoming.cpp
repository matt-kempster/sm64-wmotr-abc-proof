// Screen uninterrupted and restarted flights from both JP arch launch banks.
// Air and first ground update are a local approximation. Confirm with arch_incoming.py.
#define main edge_main
#include "arch_edge.cpp"
#undef main

struct Stats {
    long trials=0, restarts=0, hit=0, lands=0, area=0;
    map<string,pair<float,string>> best;
    void keep(string kind,float score,Input start,int r,int t,int b,int rel,int c,int m,int rc,Air a){
        if(best.count(kind)&&best[kind].first<=score)return;
        ostringstream o;
        o<<kind<<" "<<setprecision(10)<<score<<" "<<start.n<<" "<<start.x<<" "<<start.y
          <<" "<<r<<" "<<t<<" "<<b<<" "<<rel<<" "<<c<<" "<<m
          <<" "<<rc<<" "<<a.n<<" "<<a.m.x<<" "<<a.m.y<<" "<<a.m.z<<" "<<a.m.s<<" "<<a.m.a
          <<" "<<a.m.f<<" "<<a.vy<<" "<<a.b;
        best[kind]={score,o.str()};
    }
};
int main(int argc,char **argv){
    if(argc!=3)return 1;
    init();
    auto data=readall(argv[1]);
    assert(!data.empty());
    int samples=atoi(argv[2]);
    vector<Stats> all(data.size());
    #pragma omp parallel for schedule(dynamic,3)
    for(int i=0;i<int(data.size());++i){
        auto u=data[i];
        auto &z=all[i];
        mt19937 gen(517745+i);
        for(int j=0;j<samples;j++){
            int r=int(gen()%65536),t=1+int(gen()%28),b=int(gen()%65536);
            if(j<65){r=b=j*1024;t=16;}
            else if(j%2==0){
                int sign=u.a.m.a<0?-1:1;
                r=sign*int(6000+gen()%15000);
                t=1+int(gen()%18);
                b=-sign*int(gen()%21000);
            }
            int rel=(int(gen()%8)-4)*8192,c=int(gen()%65536);
            ++z.trials;
            Air a=u.a;
            int m=0;
            for(int l=0;l<2;l++){
                int rc=0;
                while(a.n<65){
                    rc=a.update(l?c:(a.n<t?r:b));
                    if(rc==-2||rc==-1||rc==-4)break;
                    auto &p=a.m;
                    float d=hypotf(p.x-1596.456177f,p.z+5740.785645f);
                    float d3=hypotf(d,p.y+2270.000244f);
                    float yerr=abs(int(s16(p.a+14224)));
                    if(rc==-3){
                        if(p.f==1510)++z.lands;
                        z.keep("land",hypotf(hypotf(p.x-993,p.z+5614),p.y+2369),u,r,t,b,rel,c,m,rc,a);
                        if(p.f==1510)z.keep("on1510",-p.s,u,r,t,b,rel,c,m,rc,a);
                        break;
                    }
                    if(rc==1)a.vy=min(37.5f,a.vy+2);
                    if(p.f==1510)++z.hit;
                    if(d3<300)++z.area;
                    z.keep("air",d3,u,r,t,b,rel,c,m,rc,a);
                    if(a.vy==-48)z.keep("vy",d3,u,r,t,b,rel,c,m,rc,a);
                    if(abs(p.y+2270)<100)z.keep("height",d3,u,r,t,b,rel,c,m,rc,a);
                    if(p.y>=-2369)z.keep("top",d3,u,r,t,b,rel,c,m,rc,a);
                    if(yerr<1024)z.keep("heading",d3,u,r,t,b,rel,c,m,rc,a);
                    if(l)z.keep("again",d3,u,r,t,b,rel,c,m,rc,a);
                    z.keep("cost",d3+yerr*.1f+fabsf(p.s-310.34048f)*3+fabsf(a.vy+48)*3,u,r,t,b,rel,c,m,rc,a);
                }
                if(l||rc!=-3||a.m.s<190)break;
                M off=a.m;
                int q;
                if(slide(off,rel,q)!=1||off.s<=200)break;
                m=a.n;
                ++z.restarts;
                a=Air{off};
            }
        }
    }
    Stats total;
    for(auto &z:all){
        total.trials+=z.trials;total.restarts+=z.restarts;total.lands+=z.lands;
        total.hit+=z.hit;total.area+=z.area;
        for(auto &kv:z.best)cout<<kv.second.second<<"\n";
    }
    cerr<<"plans "<<total.trials<<" restarts "<<total.restarts<<" over1510 "<<total.hit
        <<" lands1510 "<<total.lands<<" within300 "<<total.area<<"\n";
}
