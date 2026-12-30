// Forward test on the six floor 982 input banks used by pinReturn.cpp.
// "replay" denotes a prefix whose drop is checked in pinReturn.py. All
// pre-drop checkpoints and walk/slide continuations here are calculator rows.
#define PSS_PIN_RETURN
#include "turn-drop1191.cpp"

struct Tile {
    float x0,x1,y0,y1,z0,z1;
    bool contains(const M& m)const{
        return m.f==1220 && x0<=m.x&&m.x<=x1 && y0<=m.y&&m.y<=y1 && z0<=m.z&&m.z<=z1;
    }
};
vector<Tile> tiles;
using Key=tuple<int,int,int>;
map<Key,pair<int,M>> checks;
int tile(const M& m){
    if(m.f==1220)for(int i=0;i<8;i++)if(tiles[i].contains(m))return i;
    return -1;
}
int gap(int a){
    if(-23632<=a&&a<=-23201)return 0;
    return min(abs(int(s16(a+23632))),abs(int(s16(a+23201))));
}
struct Item{
    long long n=0;
    double best=-1e30;
    string record;
    void take(double v,int b,const Seed&r,int t,M m,int k){
        n++;
        if(v<best)return;
        ostringstream out;
        out<<setprecision(12)<<b<<","<<r.batch<<","<<r.id<<","<<t<<","<<m.x<<","<<m.y<<","<<m.z<<","<<m.s<<","<<m.a<<","<<m.f<<","<<k;
        if(v>best||out.str()<record){record=out.str();best=v;}
    }
    void join(const Item& a){
        n+=a.n;
        if(a.best>best||(a.best==best&&a.record<record)){best=a.best;record=a.record;}
    }
};
using Counts=map<string,Item>;
Counts total;
void scan(int b,const vector<Seed>& rows){
    #pragma omp parallel
    {
        Counts c;
        #pragma omp for schedule(dynamic,512)
        for(int i=0;i<int(rows.size());i++){
            auto& r=rows[i]; M m=r.m;
            auto it=as_const(checks).find({b,r.batch,r.id});
            bool jp=it!=checks.end();
            bool matched=false;
            for(int t=r.t+1;t<=3795&&abs(m.s)>=235;t++){
                int w=frame(m);
                if(w < -1)break;
                auto count=[&](string name,double score,int k=-1){
                    c[name].take(score,b,r,t,m,k);
                    if(jp)c["replay-"+name].take(score,b,r,t,m,k);
                };
                if(w==-1){
                    if(jp){
                        auto [e,p]=it->second;
                        assert(e==t&&p.a==m.a&&p.f==m.f&&p.s==m.s&&p.x==m.x&&p.y==m.y&&p.z==m.z);
                        matched=true;
                    }
                    // Vertical velocity starts at zero in ordinary freefall.
                    // A sampled floor test accepts at most 78 below contact
                    // plus truncation. Grant 80, the entire last movement
                    // and +0.16 speed per update for all positive fast rows.
                    count("drop",m.s);
                    if(m.y<-1935.41f)break;
                    count("drop-high",m.s);
                    if(m.s<0)break;
                    int n=0;float y=m.y,vy=0;
                    do{n++;for(int q=0;q<4;q++)y+=vy*.25f;vy=max(-75.f,vy-4);}while(y>=-1935.41f);
                    float hi=m.s+.16f*n;
                    count("drop-high-positive",hi);
                    if(hi>=288.390625f){
                        count("drop-high-possible-speed",-gap(m.a));
                        // Grant +10 independently on top of all speed, and
                        // arbitrary headings, without additional wall pushes.
                        double dist=hypot(max({1456.-m.x,0.,m.x-1608.}),max({-1913.-m.z,0.,m.z+1529.}));
                        count("drop-range",n*(double(hi)+10.02)-dist);
                        if(!gap(m.a))count("drop-combined",hi);
                    }
                    break;
                }
                if(m.f!=1220)continue;
                count("ground",m.s);
                int k=tile(m);if(k<0)continue;
                count("tile",m.s,k);
                count("tile"+to_string(k),m.s,k);
                count("tile-magnitude",abs(m.s),k);
                int travel=s16(m.a+(m.s<0?32768:0));
                count("tile-travel",-gap(travel),k);
                if(m.s<0){
                    count("tile-negative",-gap(m.a),k);
                    if(abs(m.s)>=288.390625f)count("tile-negative-fast",-gap(m.a),k);
                }
                if(m.s<=0)continue;
                count("tile-positive",-gap(m.a),k);
                if(m.s>=288.390625f&&m.s<=292){
                    count("tile-speed",-gap(m.a),k);
                    if(!gap(m.a))count("tile-match",m.s,k);
                }
                bool automatic=abs(int(s16(ts[1220].ang-m.a)))<16384;
                if(automatic)count("tile-downhill",m.s,k);
                if(m.s>=288.390625f)count("tile-atleast",-gap(m.a),k);
            }
            if(jp)assert(matched);
        }
        #pragma omp critical
        for(auto& [name,a]:c)total[name].join(a);
    }
    cerr<<b<<" "<<rows.size()<<endl;
}
int main(int argc,char** argv){
    assert(argc==2);init();
    string dir=argv[1],line;
    ifstream f(dir+"/latealt.csv");
    while(getline(f,line)){
        if(line.find("0,1220,")!=0)continue;
        replace(line.begin(),line.end(),',',' ');
        istringstream a(line);int band,id;
        Tile u;assert(a>>band>>id>>u.x0>>u.x1>>u.y0>>u.y1>>u.z0>>u.z1);
        tiles.push_back(u);
    }
    assert(tiles.size()==8);
    ifstream g(dir+"/pinReturn.pads");
    while(getline(g,line)){
        istringstream a(line);int b,i,k,t;M m;string name;
        assert(a>>name>>b>>i>>k>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f);
        checks[{b,i,k}]={t,m};
    }
    assert(checks.size()==22);
    scan(0,inputs());
    scan(1,walks("../west1509/bends",100000));
    scan(2,walks("../west1509/seeds",10000));
    scan(3,walks("../sweep1184/seeds",0));
    scan(4,walks("../sweep1184/east-seeds",0));
    scan(5,walks("../sweep1184/tune-seeds",0));
    assert(total.at("replay-drop").n==22);
    cout<<"test,rows,max_score,bank,batch,id,sample,x,y,z,speed,yaw,floor,tile\n";
    for(auto& [name,a]:total)cout<<name<<","<<a.n<<","<<setprecision(12)<<a.best<<","<<a.record<<"\n";
}
