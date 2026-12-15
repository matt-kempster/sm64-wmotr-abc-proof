// Straight backward from a yaw-zero reset. Enumerate the complete binary32
// rear X interval on the fixed grid of this binade, then follow each mouth.
#include "../late-1042/search/motion.h"

constexpr int lo=-7536*2048, hi=-5178*2048;
constexpr float start=-383.783966064453125f;
constexpr float mouth=start+7;
constexpr int endSample=3691; // 299.783966
struct Hits {
    bool inner=false,outer=false;
    void step(int,float,float,float,int,float,float) {}
    void touch(int,float,int id,float,float,float) {
        inner |= id==903;
        outer |= id==1034;
    }
};
struct Summary {
    int first=0,at=0,yaw=0,second=0;
    int gate=0,exit=0;
    bool pair=false;
    int x1189=0, t1189=0;
    float east=-10000;
};
Summary follow(int raw) {
    M m{raw/2048.f,-4587,6475,start,0,1795};
    Summary r;
    for(int n=3608;n<=endSample;n++) {
        Hits hits;
        int w=frame(m,hits);
        if(hits.inner && hits.outer) r.pair=true; // deliberately allow either order
        if(w<0) { r.exit=w; break; }
        if(w>0) {
            if(!r.first) {
                r.first=w; r.at=n; r.yaw=m.a;
            } else if(!r.second) r.second=w;
            if(w==1189 && !r.t1189) { r.t1189=n; r.x1189=m.a; }
        }
        if(n<=3684) r.east=max(r.east,m.x);
        if(n==3614) {
            if(m.s!=mouth || m.a!=0 || m.z>4067 || m.x< -6869 || m.x> -5845 || m.y<=-4600) break;
            r.gate=1;
        }
    }
    return r;
}
struct Counts {
    int total=0,air=0,pairs=0,turns=0;
    int earliest=9999,yaw=0,raw=0;
    float east=-10000;
    set<int> next;
    void add(int i, const Summary& r) {
        total++; air+=r.exit==-1; pairs+=r.pair;
        next.insert(r.second); east=max(east,r.east);
        if(r.t1189) {
            turns++;
            if(r.t1189<earliest) { earliest=r.t1189; yaw=r.x1189; raw=i; }
        }
    }
};
int main() {
    init();
    auto ref=follow(-12084678);
    assert(ref.gate && ref.first==1135 && ref.at==3637 && ref.yaw==15514);
    cout<<setprecision(16); cerr<<setprecision(16);
    vector<Summary> rows(hi-lo+1);
    #pragma omp parallel for schedule(dynamic,2048)
    for(int i=lo;i<=hi;i++) rows[i-lo]=follow(i);
    map<tuple<int,int,int>,Counts> result;
    int gate=0, ranges=0, totalpair=0;
    cout<<"rear_X_first,rear_X_last,count,wall,sample,yaw,speed\n";
    for(int i=lo;i<=hi;) {
        auto &r=rows[i-lo];
        if(!r.gate) { i++; continue; }
        auto key=make_tuple(r.first,r.at,r.yaw);
        int j=i;
        while(i<=hi) {
            auto &q=rows[i-lo];
            if(!q.gate || make_tuple(q.first,q.at,q.yaw)!=key) break;
            gate++; totalpair+=q.pair;
            result[key].add(i,q); i++;
        }
        ranges++;
        cout<<j/2048.<<','<<(i-1)/2048.<<','<<i-j<<','<<r.first<<','<<r.at
            <<','<<r.yaw<<','<<(r.at? -(start+(r.at-3607)):0)<<'\n';
    }
    cerr<<"rear "<<hi-lo+1<<" mouth "<<gate<<" ranges "<<ranges<<" pair_candidates "<<totalpair<<'\n';
    for(auto& [k,r]:result) {
        auto [w,n,a]=k;
        cerr<<w<<' '<<n<<' '<<a<<" count "<<r.total<<" air "<<r.air
            <<" both "<<r.pairs<<" turns1189 "<<r.turns;
        if(r.turns) cerr<<" first "<<r.earliest<<" yaw "<<r.yaw<<" raw "<<r.raw;
        cerr<<" maxEast3684 "<<r.east<<" second";
        for(int i:r.next) cerr<<' '<<i;
        cerr<<'\n';
    }
}
