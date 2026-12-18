// Project the JP neutral landing onto the flat rear walk, then use the
// existing PSS ground calculator. Verify selected rows in the game.
#include "pair1198.h"

struct Air {int x,y; float px,py,pz,v; int cam,f;};
struct Walk {int x,y,h;};
struct Watch:Pair {
    bool grazed=false;
    void touch(int q,float r,int id,float x,float z,float y){
        if(id==1189) grazed=true;
        Pair::touch(q,r,id,x,z,y);
    }
};
struct Example {
    double score;
    int id,t,w;
    Walk walk;
    M m;
    float rear;
    bool operator<(const Example& b) const {
        return tie(score,id,t,walk.h)<tie(b.score,b.id,b.t,b.walk.h);
    }
};
struct Stats {
    long long rows=0, arrivals=0, first=0, early=0, eligible=0, fastGraze=0;
    map<int,long long> second;
    map<string,long long> counts;
    map<string,Example> best;
    void offer(const string& key,const Example& e){
        ++counts[key];
        auto p=best.find(key);
        if(p==best.end()||e<p->second)best[key]=e;
    }
    void merge(const Stats& s){
        rows+=s.rows;arrivals+=s.arrivals;first+=s.first;early+=s.early;
        eligible+=s.eligible;fastGraze+=s.fastGraze;
        for(auto [i,n]:s.second)second[i]+=n;
        for(auto [k,n]:s.counts)counts[k]+=n;
        for(auto& [k,e]:s.best)if(!best.count(k)||e<best[k])best[k]=e;
    }
};
void test(const Air& a,int i,const Walk& b,Stats& out){
    // Walking adds 1.1 to negative speed on the flat floor. Four float
    // additions matter here. The sidestep on 735 sets the next yaw to zero.
    float v=a.v+1.1f, x=a.px;
    float dx=v*sn(b.h)*.25f;
    for(int j=0;j<4;++j)x+=dx;
    M m{x,-4587,6475,v,0,1795};
    int turns=0, last=0;
    out.rows++;
    bool grazed=false;
    for(int t=3608;t<=3707 && fabsf(m.s)>=270;t++){
        Watch q;
        int w=frame(m,q);
        auto add=[&](const string& name,double score){
            out.offer(name,{score,i,t,w,b,m,x});
        };
        if(q.pair)add("pair",-fabsf(m.s));
        if(q.grazed && !grazed){
            grazed=true;
            if(fabsf(m.s)>=306)out.fastGraze++;
            add("contact1189",-fabsf(m.s));
        }
        if(w<0){
            if(t<=3614){
                out.early++;
                if(w==-1)add("freefall",-fabsf(m.s));
            }
            break;
        }
        if(t==3614)out.arrivals++;
        if(t==3638&&m.s>0)out.eligible++;
        if(!w)continue;
        if(!turns && w==1135)out.first++;
        if(++turns==2)out.second[w]++;
        switch(w){
            case 1135: case 1136: case 1007: case 1008: case 1009: case 1191: case 1192:
            case 1194: case 1044: case 1186: case 1041: case 1184: case 1038: case 1042:
            case 1188: case 1189: case 1190: case 1034: case 1201:
                add(to_string(w)+(m.s>0?"+":"-"),-fabsf(m.s));
        }
        if(w==1189 && m.s>0){
            double d=hypot(m.x-1889.306640625,m.z+5819.15185546875);
            int delta=abs(int(s16(m.a+14033)));
            add("distance1189",d);
            add("heading1189",delta);
            add("combined1189",d+delta*.04+max(0.f,312.69223f-m.s)*5);
            if(last==1041)add("via1041",-m.s);
        }
        if(w==1201 && m.s>0)add("heading1201",abs(int(s16(m.a-20560))));
        last=w;
    }
}

int main(int argc,char** argv){
    assert(argc==3);
    init();
    ifstream in(argv[1]),lookup(argv[2]);
    vector<Air> data;
    Air p;
    while(in>>p.x>>p.y>>p.px>>p.py>>p.pz>>p.v>>p.cam>>p.f){
        assert(p.py==-4587 && p.f==1795 && p.pz<=6475 && p.pz>6400);
        data.push_back(p);
    }
    vector<Walk> raw;
    Walk a;
    while(lookup>>a.h>>a.x>>a.y)raw.push_back(a);
    assert(!raw.empty() && !data.empty());
    // Controller-to-yaw lookup from rear-walk/walk.py. Angles in the
    // same 16-unit table bin give identical flat-step displacement.
    map<int,vector<Walk>> cache;
    vector<const vector<Walk>*> options;
    long long headings=0;
    for(auto &r:data) {
        auto &list=cache[r.cam];
        if(list.empty()){
            set<int> bins;
            for(auto v:raw) {
                int d=s16(v.h+r.cam+32768);
                v.h=s16(-32768+clamp(d,-2048,2048));
                if(bins.insert(uint16_t(v.h)>>4).second)list.push_back(v);
            }
        }
        options.push_back(&list); headings+=list.size();
    }
    cerr<<"projected "<<data.size()<<" angles "<<raw.size()<<" cameras "<<cache.size()
        <<" combinations "<<headings<<endl;
    Stats total;
    #pragma omp parallel
    {
        Stats local;
        #pragma omp for schedule(dynamic,16)
        for(int i=0;i<int(data.size());++i)
            for(auto b:*options[i])test(data[i],i,b,local);
        #pragma omp critical
        total.merge(local);
    }
    cerr<<"tested "<<total.rows<<" early "<<total.early<<" through3614 "<<total.arrivals
        <<" first1135 "<<total.first<<" positive3638 "<<total.eligible<<" fast1189push "<<total.fastGraze<<endl;
    for(auto [k,n]:total.second)cerr<<"second "<<k<<" "<<n<<endl;
    cout<<setprecision(11);
    for(auto &[key,e]:total.best){
        auto r=data[e.id];
        cout<<key<<" "<<total.counts[key]<<" "<<r.x<<" "<<r.y<<" "<<e.walk.x<<" "<<e.walk.y
            <<" "<<e.walk.h<<" "<<e.rear<<" "<<e.t<<" "<<e.w<<" "<<e.m.x<<" "<<e.m.y
            <<" "<<e.m.z<<" "<<e.m.s<<" "<<e.m.a<<" "<<e.m.f<<" "<<e.score<<"\n";
    }
}
