// JP input prefixes followed by the shared static ground model. Stop at air.
#include "pair1198.h"

struct Start {string src; int id,t; M m;};
bool nearRail(int w){return w==1022 || w==1026;}
bool farRail(int w){return w==1184 || w==1196;}
struct Observe:Pair {
    float prevY=0, descent=-1e6;
    bool far=false, inner=false;
    void step(int q,float x,float y,float z,int f,float vx,float vz){
        Pair::step(q,x,y,z,f,vx,vz);
        if(q>1)finish(y);
        prevY=y;
    }
    void finish(float y){descent=max(descent,prevY-y);}
    void touch(int q,float r,int w,float x,float z,float y){
        Pair::touch(q,r,w,x,z,y);
        if(q && farRail(w))far=true;
        if(q && nearRail(w))inner=true;
    }
};
struct Result {long n=0; double cost=1e20; string desc;};
map<string,Result> results;
long rows=0;
void trace(const Start &r){
    M m=r.m;
    ++rows;
    int near=0,far=0;
    float descent=-1e6;
    bool touched=false,brush=false,via1201=false;
    string turns;
    for(int t=r.t+1;t<=3750 && abs(m.s)>=265;t++){
        Observe obs;
        int w=frame(m,obs);
        if(w>0)turns+=" "+to_string(w);
        auto keep=[&](const char *key,double cost){
            auto &b=results[key];
            ++b.n;
            if(cost>=b.cost)return;
            b.cost=cost;
            ostringstream o;
            o<<setprecision(10)<<r.src<<" "<<r.id<<" at "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" via"<<turns;
            b.desc=o.str();
        };
        if(w==1201){
            via1201=true;
            if(m.s>0)keep("glanceHeading",abs(int(s16(m.a-19296))));
        }
        if(obs.inner && !nearRail(w))brush=true;
        if(w==-1 && t>=3650 && t<=3672 && abs(m.s)>=306){
            double d=hypot(m.x-921.32,m.z+5599.14);
            keep("earlyInAir",d);
            if(brush)keep("brushAir",d);
            if(via1201)keep("via1201Air",d);
        }
        if(w==-1 && abs(m.s)>=306 && hypot(m.x-1683,m.z+6267)<200){
            keep("cornerAir",t);
            if(brush)keep("cornerBrush",t);
        }
        if(obs.pair)keep("pair",-abs(m.s));
        if(near && !far){
            touched|=obs.far;
            if(w>=0){
                obs.finish(m.y);
                descent=max(descent,obs.descent);
            }
            if(w==-1){
                keep(touched?"airWithFarPush":"airBeforeFarPush",t);
                keep("airNearTarget",hypot(m.x-1221.522,m.z+5667.026));
            }
            if(w< -1)keep("unmodelled",t);
            if(w>0){
                far=w;
                if(farRail(w)){
                    keep("cross",-abs(m.s));
                    keep("descent",-descent);
                    keep("left",m.x);
                    keep("right",-m.x);
                    if(w==1184)keep("1184",-abs(m.s));
                    if(w==1196)keep("1196",-abs(m.s));
                    if(m.s>=321.58746f)keep("fast",m.x);
                }else keep("other",-abs(m.s));
            }
        }
        if(near && farRail(far) && w==1189)keep("via1189",-abs(m.s));
        if(near && farRail(far) && w==1031)keep("via1031",-abs(m.s));
        if(near && w==-1){
            keep("firstAir",t);
            if(t<3674)keep("earlyAir",-abs(m.s));
            if(farRail(far))keep("airAfterFar",t);
        }
        if(near && t==3674 && w>=0){
            keep("closest",hypot(m.x-1221.522,m.z+5667.026));
            if(farRail(far))keep("speed3674",-abs(m.s));
        }
        if(!near && nearRail(w)){
            near=w;
            keep("approach",-abs(m.s));
            keep("west",m.x);
            keep("east",-m.x);
            if(w==1026)keep("1026",-abs(m.s));
        }
        if(w<0)break;
    }
}
void report(string title){
    cout<<title<<" "<<rows<<" rows\n";
    for(auto &[k,v]:results)cout<<k<<" n="<<v.n<<" cost="<<setprecision(10)<<v.cost<<" "<<v.desc<<"\n";
    results.clear();rows=0;
}
int main(int argc,char **argv){
    init();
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
    assert(string(argv[1])=="--archive");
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
}
