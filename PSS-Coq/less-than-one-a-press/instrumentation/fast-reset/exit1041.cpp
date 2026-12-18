// Ground-only follow-up to front1191, retaining turns on 1198 and both speed signs.
#include "pair1198.h"

struct Start {string src; int id,t; M m;};
struct Best {
    long long n=0;
    double score=1e20;
    string desc;
    void record(double cost,const Start &r,int sample,const M &m,const vector<int>&turns) {
        n++;
        if(cost>=score)return;
        score=cost;
        ostringstream s;
        s<<setprecision(10)<<r.src<<" "<<r.id<<" from "<<r.t<<" at "<<sample<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" via";
        for(int w:turns)s<<" "<<w;
        desc=s.str();
    }
};
map<string,Best> best;
long long rows=0,steps=0,pairs=0;
constexpr float speed=315.6427001953125f;

// Keep actual position and floor. Diagnostic only, try the approach yaw
// and the forward speed that would arrive on 1189 at exactly +315.642700.
// Permit 1..5 movements before 1041, no turn between 1041 and 1189.
void transfer(const Start &r,const M &origin,int t,const vector<int>&turns){
    if(origin.x<1050||origin.x>2450||origin.z< -5600||origin.z> -3700||origin.y< -3000||origin.y> -1750)return;
    for(int j=1;j<=5;j++){
        auto m=origin;
        m.s=speed+3+j;m.a=-20696;
        bool ok=true;
        for(int i=1;i<=j;i++){
            int w=frame(m);
            if(w!=(i==j?1041:0)){ok=false;break;}
        }
        if(!ok||frame(m)||frame(m)||frame(m)!=1189)continue;
        assert(m.a==-14322&&m.s==speed);
        double d=hypot(m.x-1903.3,m.z+5795.4);
        if(d>.5)continue;
        for(int i=1;i<=4;i++){
            Pair p;
            int w=frame(m,p);
            if(i<4?w!=0:w!=-1||!p.pair||m.x<919){ok=false;break;}
        }
        if(!ok)continue;
        string key="supply"+to_string(j);
        best[key].record(speed+3+j-abs(origin.s),r,t,origin,turns);
        if(origin.s>0)best[key+"pos"].record(speed+3+j-origin.s,r,t,origin,turns);
    }
}

void trace(const Start&r) {
    rows++;
    M m=r.m;
    vector<int> turns;
    int prev=0;
    for(int i=1;i<=120&&abs(m.s)>=245;i++){
        Pair p;
        int w=frame(m,p);
        steps++;pairs+=p.pair;
        if(w<0)break;
        if(w)turns.push_back(w);
        auto keep=[&](const char*key,double cost){best[key].record(cost,r,r.t+i,m,turns);};
        if(w==1041||w==1045){
            keep(w==1041?"speed1041":"speed1045",-abs(m.s));
            if(m.s<0 && w==1041){
                double d=hypot(m.x-1366.56,m.z+5119.64);
                int a=abs(int(s16(m.a+7328)));
                keep("pos1041",d);
                keep("angle1041",a);
                if(d<5)keep("close1041",m.s);
                if(a<512)keep("aimed1041",m.s);
            }
        }
        if(w==1189){
            double d=hypot(m.x-1903.3,m.z+5795.4);
            int a=abs(int(s16(m.a+14322)));
            keep("fast1189",-abs(m.s));
            if(m.s>0){
                keep("positive", -m.s);
                keep("near",d);
                keep("yaw",a);
                if(d<1)keep("within1",-m.s);
                if(m.s>=300)keep("near300",d);
                if(m.s>=speed)keep("near315",d);
                if(prev==1041||prev==1045){
                    keep(prev==1041?"via1041":"via1045",-m.s);
                    keep("viaNear",d);
                    keep("viaYaw",a);
                }
            }
        }
        if(w)prev=w;
        transfer(r,m,r.t+i,turns);
        if(m.x>0 && m.z< -3800 && m.z> -6600){
            double d=hypot(m.x-1366.56,m.z+5119.64);
            if(abs(m.s)>=speed+3){
                keep("1041fast",d);
                if(m.s<0)keep("1041signed",d);
                if(abs(m.s)==speed+3)keep("1041exact",d);
            }
            if(d<100)keep("1041within100",-abs(m.s));
            if(abs(m.s)>=speed)keep("1189fast",hypot(m.x-1903.3,m.z+5795.4));
        }
    }
}

int main(){
    init();
    for(string file:{"../fast1001/rows",
                     "../air1044/starts",
                     "../angled-downhill/gen.starts",
                     "../angled-downhill/all.starts",
                     "../before1190/variants",
                     "../late-branches/short",
                     "../positive-join/kicks",
                     "../positive-join/varied",
                     "../fork-kick/kick",
                     "../into-1194/new",
                     "../into-1194/delay",
                     "../into-1194/exact",
                     "../access1181/fresh",
                     "../lip-early/starts",
                     "../lip-early/fine",
                     "../short1190/new",
                     "../short1190/fine",
                     "../short1190/cam",
                     "../short1190/zoom",
                     "../join1041/fresh",
                     "../lip-walk/both",
                     "../side1026/walk",
                     "../side1026/lip-jump",
                     "../walk1205/aim",
                     "../walk1205/zoom",
                     "../walk1205/lip-attack",
                     "../walk1205/neighborhood",
                     "../walk1205/other",
                     "../walk1205/outer"}){
        ifstream in(file);assert(in);
        string row;
        while(getline(in,row)){
            Start r;
            r.src=file;
            istringstream ss(row);
            string tag;
            int j,x,y,u,v;
            if(file=="../fast1001/rows")ss>>r.src>>r.t>>r.id;
            else if(file=="../lip-walk/both")ss>>r.id>>j>>x>>y>>u>>r.t;
            else ss>>r.id>>tag>>j>>x>>y>>u>>v>>r.t;
            auto &m=r.m;
            ss>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(ss);
            trace(r);
        }
    }
    cout<<"starts "<<rows<<" movements "<<steps<<" pairs "<<pairs<<endl;
    for(auto &[key,b]:best)cout<<key<<" n="<<b.n<<" best="<<setprecision(10)<<b.score<<" "<<b.desc<<"\n";
}
