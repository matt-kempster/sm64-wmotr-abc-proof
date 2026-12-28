// First ground movement at 1507 or, with --all, 1507 through 1511.
// Use the rear_incoming.cpp banks. Ask whether an immediate automatic slide could
// leave the ground. The camera requirement remains a separate JP test.
#include "pair1198.h"

struct Event : Pair {
    float low=1e9;
    bool pushed=false;
    void touch(int q,float r,int id,float x,float z,float y){
        pushed=true;
        Pair::touch(q,r,id,x,z,y);
    }
};

struct Record {
    int id,t,w;
    string src;
    M m;
};
struct Best {double score=1e20; Record row;};
map<string,Best> best;
struct Summary {long visits=0,eligible=0,tests=0,air=0,pair=0,both=0;float low=1e9f;};
Summary byFloor[5];
long attempts=0, drops=0, unsupported=0, pushes=0, pairs=0;
void keep(string tag,double score,const Record &row){
    if(score<best[tag].score)best[tag]={score,row};
}

// The interpolated controls represent the slide's intended angle relative
// to slideYaw and magnitude/32. They are a relaxed screen, not raw sticks.
void test(const Record& row,int relative,float mag){
    ++attempts;
    M m=row.m;
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
    float before=sqrtf(vx*vx+vz*vz);
    float forward=cs(relative);
    if(forward<0 && m.s>=0)forward*=.5f+.5f*m.s/100.f;
    float loss=mag*forward*.02f+.98f;
    vx+=vz*mag*sn(relative)*.05f;
    vz-=vx*mag*sn(relative)*.05f;
    float after=sqrtf(vx*vx+vz*vz);
    Tri& slope=ts[m.f];
    auto& stat=byFloor[m.f-1507];++stat.tests;
    float a=10.f*sqrtf(slope.x*slope.x+slope.z*slope.z);
    vx=(vx*before/after+a*sn(slope.ang))*loss;
    vz=(vz*before/after+a*cs(slope.ang))*loss;
    Event e;
    int floor=m.f;
    for(int q=1;q<=4;q++){
        float x=m.x+ts[floor].y*(vx*.25f), z=m.z+ts[floor].y*(vz*.25f),h;
        e.step(q,x,m.y,z,floor,vx,vz);
        wall(x,m.y+30,z,24,q,e);
        wall(x,m.y+60,z,50,q,e);
        floor=floorAt(x,m.y,z,h);
        if(!floor){++unsupported;break;}
        e.low=min(e.low,x);
        if(m.y>h+100.f){
            ++drops;++stat.air;
            if(e.pair)++stat.both;
            keep("air",hypot(x-919.082275,z+5597.662109),row);
            break;
        }
        m.x=x;m.z=z;m.y=h;
    }
    stat.low=min(stat.low,e.low);stat.pair+=e.pair;
    pushes+=e.pushed;
    pairs+=e.pair;
    keep("minX",e.low,row);
}
// Decode each controller-bank row up to its initial floor. Later fields
// have unrelated metadata. "line" below is zero based within the raw file.
vector<Record> readStarts(){
    vector<string> files;
    for(int t:{3601,3602,3603,3607})files.push_back("air1026/sample"+to_string(t));
    for(string prefix:{"starts","coast"})for(int row:{1,9043,14485})
        files.push_back("movement1512/"+prefix+to_string(row));
    for(string f:{"fast1001/rows","air1044/starts","angled-downhill/gen.starts",
            "angled-downhill/all.starts","before1190/variants","late-branches/short",
            "positive-join/kicks","positive-join/varied","fork-kick/kick","into-1194/new",
            "into-1194/delay","into-1194/exact","access1181/fresh","lip-early/starts",
            "lip-early/fine","short1190/new","short1190/fine","short1190/cam",
            "short1190/zoom","join1041/fresh","lip-walk/both","side1026/walk",
            "side1026/lip-jump","walk1205/aim","walk1205/zoom","walk1205/lip-attack",
            "walk1205/neighborhood","walk1205/other","walk1205/outer"})files.push_back(f);
    vector<Record> records;
    for(string f:files){
        ifstream in("../"+f);assert(in);
        string line;
        int id=0;
        while(getline(in,line)){
            Record r{};
            r.src=f;r.id=id++;
            istringstream s(line);
            if(f=="fast1001/rows")s>>r.src>>r.t>>r.id;
            else if(f.find("air1026/")==0){
                int n,x,y;s>>n>>x>>y;r.t=3608;
            }else{
                string tmp;
                int skip=f.find("movement1512/")==0?4:f=="lip-walk/both"?5:7;
                for(int i=0;i<skip;++i)s>>tmp;
                s>>r.t;
            }
            auto& m=r.m;
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s && r.t>3500);
            records.push_back(r);
        }
    }
    return records;
}
int main(int argc,char** argv){
    bool all=argc==2 && string(argv[1])=="--all";
    assert(argc==1 || all);
    init();
    map<string,int> banks;
    int total=0,visits=0,pass=0,pos=0,fast=0;
    map<int,int> yaw;
    map<int,int> last;
    for(auto &r:readStarts()){
        auto& m=r.m;
        ++total;
        int w=0;
        for(int t=r.t+1;t<=3750 && abs(m.s)>=301;++t){
            int u=frame(m);
            if(u<0)break;
            if(u>0)w=u;
            if(m.x<300 || m.x>2400 || m.z< -6600 || m.z> -4900)continue;
            Record p=r;p.t=t;p.w=w;
            auto& a=p.m;
            wall(a.x,a.y+60,a.z,50,0);
            wall(a.x,a.y+30,a.z,24,0);
            float h;
            a.f=floorAt(a.x,a.y,a.z,h);
            if(a.f<1507||a.f>(all?1511:1507))continue;
            auto& stat=byFloor[a.f-1507]; ++stat.visits;
            ++visits;
            if(abs(int(s16(ts[a.f].ang-a.a)))>=16384)continue;
            ++stat.eligible;
            ++pass;
            if(a.s<0 && !all)continue;
            pos+=a.s>0;
            keep("left",a.x,p);keep("right",-a.x,p);
            keep("back",a.z,p);keep("front",-a.z,p);
            keep("low",a.y,p);keep("high",-a.y,p);
            ++banks[r.src];
            fast+=a.s>=306;
            ++yaw[a.a];
            ++last[w];
            keep("fastest",-a.s,p);
            keep("closest",hypot(a.x-993.000122,a.z+5614.000488),p);
            keep("west",a.s*sn(a.a),p);
            test(p,0,0.f);
            for(int d=0;d<65536;d+=512)
                for(float mag:{.25f,.5f,.75f,1.f})test(p,d,mag);
        }
    }
    assert(total>0);
    cout<<setprecision(10)<<"rows "<<total<<" visits "<<visits<<" butt "<<pass<<" positive "<<pos
        <<" ge306 "<<fast<<" attempts "<<attempts<<" unsupported "<<unsupported
        <<" pushes "<<pushes<<" drops "<<drops<<" T11 "<<pairs<<"\n";
    for(int i=0;i<5;i++){
        const auto& b=byFloor[i];
        cout<<"floor "<<1507+i<<" visits "<<b.visits<<" eligible "<<b.eligible
            <<" tested "<<b.tests<<" drops "<<b.air<<" pairs "<<b.pair
            <<" pairedDrop "<<b.both<<" minX "<<(b.tests?b.low:0)<<"\n";
    }
    if(all)return 0;
    for(auto &[a,n]:banks)cout<<"bank "<<a<<" n "<<n<<"\n";
    for(auto &[a,n]:yaw)cout<<"yaw "<<a<<" n "<<n<<"\n";
    for(auto &[a,n]:last)cout<<"last "<<a<<" n "<<n<<"\n";
    for(auto &[tag,p]:best){
        auto& a=p.row;
        cout<<tag<<" "<<p.score<<" "<<a.src<<" "<<a.id<<" sample "<<a.t<<" wall "<<a.w<<" state";
        a.m.print();
        cout<<"\n";
    }
}
