// Static floor 982 controller prefix catalogue. Uses the same input files
// as air1026.cpp --archive. First unsupported movement terminates a row.
// No heading or posture changes supplied. Rank measured departures against
// both the T11 airborne target and required 1510 landing.
#include "pair1198.h"
struct Start {string src; int id,t; M m;};
#include "fresh_gate.h"
struct Result {long n=0; double cost=1e20; string desc;};
map<string,Result> results;
long rows=0;
void trace(const Start &r){
    M m=r.m;
    ++rows;
    ++inputRows;

    string turns;
    set<string> counted;
    for(int t=r.t+1;t<=3750 && abs(m.s)>=265;t++){
        int w=frame(m);
        if(freshOnly){
            if(w<0)break;
            gate(r,t,m);
            continue;
        }
        if(w>0)turns+=" "+to_string(w);
        int a=s16(m.a+(m.s<0?32768:0)),dy=abs(int(s16(a+14224)));
        double d=hypot(m.x-1596.456177,m.z+5740.785645);
        double miss=hypot(d,m.y+2270);
        auto keep=[&](const string &key,double cost){
            auto &b=results[key];
            if(counted.insert(key).second)++b.n;
            if(cost>=b.cost)return;
            b.cost=cost;
            ostringstream o;
            o<<setprecision(10)<<r.src<<" "<<r.id<<" at "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" heading "<<a<<" err "<<dy<<" via"<<turns;
            b.desc=o.str();
        };
        if(w < -1){keep("stopped",miss);break;}
        if(w==-1){
            keep("air",miss);
            if(d<500)keep("air500",-abs(m.s));
            if(m.y>=-2270)keep("high_air",-abs(m.s));
            if(abs(m.s)>=306){
                keep("fast_air",miss);
                if(m.y>=-2270)keep("high_fast_air",miss);
            }
            break;
        }
        if(d<500){
            keep("ground500",-abs(m.s));
            if(abs(m.s)>=306){
                keep("fast500",dy);
                keep("closest_fast500",miss);
                if(m.s>0)keep("positive_fast500",dy);
            }
            if(dy<=1024)keep("aim500",-abs(m.s));
        }
        if(m.f==1510){
            keep("1510",-abs(m.s));
            if(abs(m.s)>=306)keep("1510fast",dy);
        }
    }
}
void report(string title){
    if(freshOnly){rows=0;return;}
    cout<<title<<" "<<rows<<" rows\n";
    for(auto &[k,v]:results)cout<<k<<" n="<<v.n<<" cost="<<setprecision(10)<<v.cost<<" "<<v.desc<<"\n";
    results.clear();rows=0;
}
int main(int argc,char **argv){
    init();
    freshOnly=argc==2 && string(argv[1])=="--first-slide";
    for(int t:{3601,3602,3603,3607}){
        ifstream in("../air1026/sample"+to_string(t));assert(in);
        int j,x,y;
        M m;
        while(in>>j>>x>>y>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
            assert(t==j);
            trace({to_string(t)+" "+to_string(x),y,3608,m});
        }
        assert(in.eof() && rows);
        report(to_string(t));
    }
    if(argc==1)return 0;
    assert(freshOnly || string(argv[1])=="--archive");
    for(string prefix:{"starts","coast"})for(int row:{1,9043,14485}){
        ifstream in("../movement1512/"+prefix+to_string(row));assert(in);
        int j,w,a,e,n;
        M m;
        while(in>>j>>w>>a>>e>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)
            trace({prefix+to_string(j)+" "+to_string(w)+" "+to_string(a),e,n,m});
        assert(in.eof());
    }
    report("kick");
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
    report("archive");
    if(freshOnly)summary();
}
