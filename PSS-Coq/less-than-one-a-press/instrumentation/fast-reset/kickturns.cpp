// Static follow-up to controller kicks. Only starts in ground deceleration.
#include "pair1198.h"

struct Row {
    int route,walk,offset,exit,n;
    M start;
};
struct Best {
    long long n=0;
    double best=1e9;
    string data;
    void keep(double cost,const Row &r,int t,const M &m,const vector<int>& turns){
        ++n;
        if(cost>=best)return;
        best=cost;
        ostringstream out;
        out<<setprecision(10)<<r.route<<" "<<r.walk<<" "<<r.offset<<" "<<r.exit<<" "<<r.n
           <<" at "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" turns";
        for(int w:turns)out<<" "<<w;
        data=out.str();
    }
};
map<string,Best> results;
set<tuple<float,float,float,float>> on1511;
long long movements=0;
void run(const Row &r){
    M m=r.start;
    vector<int> turns;
    bool via84=false;
    for(int t=r.n+1;t<=3750 && abs(m.s)>=265;++t){
        Pair o;
        int w=frame(m,o);
        movements++;
        if(w>0)turns.push_back(w);
        auto keep=[&](string key,double d){results[key].keep(d,r,t,m,turns);};
        double dt=hypot(m.x-919,m.z+5599);
        double d84=hypot(m.x-1221.522,m.z+5667.026);
        if(o.pair)keep("pair",-abs(m.s));
        if(w<0){
            if(w==-1 && m.x>=0 && m.z< -3800){
                keep("drop",dt);
                if(abs(m.s)>=306)keep("fastDrop",dt);
            }
            break;
        }
        if(w==1184&&m.s>0){
            via84=true;
            keep("turn84",-m.s);
            keep("yaw"+to_string(m.a),-m.s);
        }
        if(w==1038)keep("turn38",-abs(m.s));
        if(w==1189&&m.s>0)keep("turn89",-m.s);
        if(via84&&m.s>0)keep("near84",d84);
        if(m.f==1511){
            keep("1511",-abs(m.s));
            if(abs(m.s)>=306)on1511.emplace(m.x,m.y,m.z,m.s);
        }
        if(abs(m.s)<306)continue;
        keep("near",dt);
        if(m.s*sn(m.a)<0 && m.s*cs(m.a)>0)keep("west",dt);
        if(m.x>600&&m.x<1400&&m.z< -5100&&m.z> -6300){
            keep("nearSpeed",-abs(m.s));
            if(m.s>0)keep("nearYaw",abs(int(s16(m.a+14032))));
        }
    }
}
// Separate geometry question. Would a single freely chosen heading on
// 1511 suffice for the paired upper contact over the next four movements?
void angleTest(){
    vector<M> starts;
    for(auto [x,y,z,v]:on1511)starts.push_back({x,y,z,v,0,1511});
    long long pairs=0,drops=0;
    #pragma omp parallel for reduction(+:pairs,drops)
    for(int i=0;i<int(starts.size());i++){
        for(int a=-32768;a<=32767;a++){
            M m=starts[i];m.a=a;
            for(int j=0;j<4;j++){
                Pair o;
                int w=frame(m,o);
                if(o.pair){pairs++;drops+=w==-1;break;}
                if(w<0)break;
            }
        }
    }
    cout<<"1511 poses "<<starts.size()<<" headings "<<65536LL*starts.size()
        <<" paired "<<pairs<<" paired drop "<<drops<<"\n";
}
int main(int argc,char** argv){
    init();
    Row r;
    M& m=r.start;
    int rows=0;
    while(cin>>r.route>>r.walk>>r.offset>>r.exit>>r.n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        rows++;run(r);
    }
    if(!rows||!cin.eof())return 1;
    cout<<"rows "<<rows<<" movements "<<movements<<"\n";
    if(argc==2 && string(argv[1])=="--headings")angleTest();
    for(auto &e:results)cout<<e.first<<" n="<<e.second.n<<" cost="<<setprecision(9)<<e.second.best<<" "<<e.second.data<<"\n";
}
