// Early return toward the new X=1470, Z=-2787 integer-query 1220 target.
// Use the same archive, projection and scoring helpers as into1220.
#define PSS_PIN_RETURN
#include "turn-drop1191.cpp"
using Key=tuple<int,int,int>;
map<Key,pair<int,M>> checks;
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
vector<string> nearby1541;
void aim(int b,const vector<Seed>& rows){
    constexpr double required=291.2647399902344;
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
                auto count=[&](string name,double score){
                    c[name].take(score,b,r,t,m,-1);
                    if(jp)c["replay-"+name].take(score,b,r,t,m,-1);
                };
                if(w>=0&&(m.f!=1220&&m.f!=1541))continue;
                double dist=hypot(max({1470.-m.x,0.,m.x-1471.}),max({-2788.-m.z,0.,m.z+2787.}));
                int travel=s16(m.a+(m.s<0?32768:0));
                int offset=abs(int(s16(travel+23215)));
                double nine=dist;
                for(int k=0;k<3;k++){
                    double d=hypot(max({1470.+k-m.x,0.,m.x-1471.-k}),max({-2788.+k*2-m.z,0.,m.z+2783.}));
                    nine=min(nine,d);
                }
                if(w==-1){
                    if(jp){
                        auto [e,p]=it->second;
                        assert(e==t&&p.a==m.a&&p.f==m.f&&p.s==m.s&&p.x==m.x&&p.y==m.y&&p.z==m.z);
                        matched=true;
                    }
                    count("drop",-dist);count("nine-drop",-nine);
                    if(m.y<-2022.706f||m.s<=0)break;
                    int n=0;float y=m.y,vy=0;
                    do{n++;for(int q=0;q<4;q++)y+=vy*.25f;vy=max(-75.f,vy-4);}while(y>=-2022.706f);
                    double hi=m.s+.16*n;
                    count("drop-high",hi);
                    if(hi>=required){
                        count("drop-fast",-dist);count("nine-drop-fast",-nine);
                        count("drop-fast-yaw",-offset);
                        if(offset==0)count("drop-heading",-dist);
                    }
                    break;
                }
                if(m.s>0){count("positive",-dist);count("nine-positive",-nine);}
                if(m.x>=1469&&m.x<1489&&m.z> -2789&&m.z<= -2783){
                    ostringstream line;
                    line<<setprecision(12)<<b<<","<<r.batch<<","<<r.id<<","<<t<<","<<m.x<<","<<m.y<<","<<m.z<<","<<m.s<<","<<m.a<<","<<m.f;
                    #pragma omp critical
                    nearby1541.push_back(line.str());
                }
                count("nine-either",-nine);
                if(m.f!=1220)continue;
                count("floor",-dist);count("nine-floor",-nine);
                if(m.s>0){
                    count("positive-floor",-dist);
                    count("positive-yaw",-offset);
                    if(m.s>=required){
                        count("fast",-dist);count("nine-fast",-nine);count("fast-yaw",-offset);
                    }
                }
                if(abs(m.s)>=required)count("fast-travel",-offset);
                if(dist<=50){count("near",m.s);count("near-travel",-offset);}
                if(int(m.x)==1470&&int(m.z)==-2787){
                    count("exact",m.s);count("exact-offset",-offset);
                }
            }
            if(jp)assert(matched);
        }
        #pragma omp critical
        for(auto& [name,a]:c)total[name].join(a);
    }
    cerr<<b<<" "<<rows.size()<<endl;
}
int main(int argc,char** argv){
    assert(argc==2||argc==3);init();
    string dir=argv[1],line;
    ifstream g(dir+"/pinReturn.pads");
    while(getline(g,line)){
        istringstream a(line);int b,i,k,t;M m;string name;
        assert(a>>name>>b>>i>>k>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f);
        checks[{b,i,k}]={t,m};
    }
    assert(checks.size()==22);
    aim(0,inputs());
    aim(1,walks("../west1509/bends",100000));
    aim(2,walks("../west1509/seeds",10000));
    aim(3,walks("../sweep1184/seeds",0));
    aim(4,walks("../sweep1184/east-seeds",0));
    aim(5,walks("../sweep1184/tune-seeds",0));
    assert(total.at("replay-drop").n==22);
    if(argc==3){
        sort(nearby1541.begin(),nearby1541.end());
        ofstream out(argv[2]);assert(out);
        for(auto& r:nearby1541)out<<r<<'\n';
    }
    cout<<"test,rows,max_score,bank,batch,id,sample,x,y,z,speed,yaw,floor,tile\n";
    for(auto& [name,a]:total)cout<<name<<","<<a.n<<","<<setprecision(12)<<a.best<<","<<a.record<<"\n";
}
