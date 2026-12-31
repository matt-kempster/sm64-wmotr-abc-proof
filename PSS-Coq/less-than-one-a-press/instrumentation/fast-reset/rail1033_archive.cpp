// Compare controller samples to the land1033 row of t11-cuboids.csv.
// Projection suffixes use the archived deceleration and freefall calculators.
// Build in the PSS directory with -O3 -std=c++17 -ffp-contract=off -fopenmp
// -I../../../reference-sm64-decomp/include and run from the workspace's
// build/pss-tyler/corner-study directory. Input files are the approach1494.py
// verify log, return_bank.h files and turn-drop1191.cpp --high-lip output.
// Only stdout is CSV. Diagnostics are separate and the two archives overlap.
// A match in either projection would need a separate controller replay.
#include "return_bank.h"
#include "flight1033.h"

namespace {
constexpr float loX=691.1456298828125f, hiX=691.2503662109375f;
constexpr float loZ=-5777.91162109375f, hiZ=-5777.8544921875f;
constexpr float targetY=-2347.314453125f, targetSpeed=301.09320068359375f;
constexpr int face=-13863;
double distance3(const M &m){
    return hypot(double(m.x)-clamp(m.x,loX,hiX),double(m.y)-targetY,
                 double(m.z)-clamp(m.z,loZ,hiZ));
}
int gap(int a){return abs(int(s16(a-face)));}
int binGap(int a){
    if(-13872<=a&&a<=-13857)return 0;
    return min(abs(int(s16(a+13872))),abs(int(s16(a+13857))));
}
struct Best{
    double score=INFINITY;
    int n=0;
    string row;
    void take(double v,const M &m,const string &src,int i,int sample){
        ++n;
        if(v>score)return;
        ostringstream out;
        out<<setprecision(12)<<src<<','<<i<<','<<sample<<','<<m.f<<','<<m.x<<','<<m.y<<','<<m.z
           <<','<<m.s<<','<<m.a<<','<<gap(m.a)<<','<<distance3(m);
        if(v<score||out.str()<row)score=v,row=out.str();
    }
    void report(string what)const{
        cout<<what<<','<<n<<','<<(n?row:",,,,,,,,,,")<<'\n';
    }
};

void direct(){
    // approach1494.py verify prints inherited-A observations, then asserts
    // packet-by-packet equality on the A-up replay of the same raw inputs.
    ifstream f("../approach1494/verify.log"); assert(f);
    string line;
    Best nearest,fast,air;
    int held=0,up=0;
    while(getline(f,line)){
        if(line.rfind("run ",0)==0){
            if(line.find(" True ")!=string::npos)held++;
            if(line.find(" False ")!=string::npos)up++;
        }
        auto offset=line.find("['butt slide', 1033, ");
        bool grounded=offset!=string::npos;
        if(!grounded)offset=line.find("['butt slide air', 1511, ");
        if(offset==string::npos)continue;
        string route;int t;
        istringstream in(line);in>>route>>t;assert(in);
        auto fields=line.substr(line.find(',',offset)+1);
        replace(fields.begin(),fields.end(),',',' ');
        M m{};float vx,vy,vz;
        istringstream data(fields);
        data>>m.f>>m.x>>m.y>>m.z>>m.s>>m.a>>vx>>vy>>vz;assert(data);
        if(grounded){
            nearest.take(distance3(m),m,route,0,t);
            fast.take(-m.s,m,route,0,t);
        }else air.take(distance3(m),m,route,0,t);
    }
    assert(held==9&&up==held&&nearest.n==11);
    nearest.report("controller-1033-nearest");
    fast.report("controller-1033-fastest");
    air.report("controller-air-over-1511-nearest");
}

struct Scan{
    Best road,fast,rail,depart,ready,yaw,west,hit,net,turn;
    int fastestN=0,minimumDeficit=65536,canTurn=0;
    float turnUpper=0,minZ=8192,minSpeed=1000;
    Best wideNet,wideTurn,wideNearest;
    int wideMaxN=0,wideGap=65536,wideResidual=65536,widePass=0,wideMinYaw=32768,wideMaxYaw=-32768;
    int negatives=0,longest=0;
    double wideTop=0,wideMinZ=8192,wideMinSpeed=1000,wideMaxSpeed=0;
    int minYaw=32768,maxYaw=-32768;
    long long trials=0,probes=0,lands=0,eligible=0,exact=0,low=0;
    // Generous scalar speed ceiling through the last possible landing
    // quarter. Freefall starts at vy=0, with no bounce, action change or
    // ceiling interruption. Do not require launch timing or camera access.
    void drop(const M &m,const string &src,int id,int t){
        double d=distance3(m);
        depart.take(d,m,src,id,t);
        if(int(m.y)<targetY-78){low++;return;}
        float y=m.y,vy=0,v=m.s;
        int n=0;
        // At high positive speed steering can add at most 1.5 before
        // the -1 cap adjustment. A positive start has at least +239.
        // For an initially negative speed we check below that even +3.86
        // every movement cannot make it positive within the height window.
        assert(abs(m.s)>=239);
        while(int(y)>=targetY-78){
            ++n;
            if(m.s>0)v=((v-.35f)+1.5f)-1.f;
            for(int q=0;q<4;q++)y+=vy*.25f;
            vy=max(-75.f,vy-4.f);
        }
        // Also grant a steering action from the drop. Allow full turning
        // and full forward acceleration together until the last possible
        // snap (even a quarter beyond the useful height). No intermediate
        // rebound, wall turn or renewed flight is covered here.
        longest=max(longest,n);
        if(m.s<0){
            ++negatives;
            assert(double(m.s)+3.86*n<0);
        }
        // A separate relaxed comparison gives +0.16 per movement,
        // asks for only +301.08 and accepts the facing's full trig bin.
        // It does not relax the landing height or require a camera yaw.
        double high=double(m.s)+.16*n;
        int broad=binGap(m.a)-513*n;
        if(m.s>0 && broad<=0){
            wideTurn.take(-high,m,src,id,t);
            wideTop=max(wideTop,high);
        }
        if(high>=301.08){
            wideNet.take(broad,m,src,id,t);
            wideNearest.take(d,m,src,id,t);
            wideGap=min(wideGap,binGap(m.a));wideResidual=min(wideResidual,broad);
            widePass+=broad<=0;wideMaxN=max(wideMaxN,n);
            wideMinYaw=min(wideMinYaw,m.a);wideMaxYaw=max(wideMaxYaw,m.a);
            wideMinZ=min(wideMinZ,double(m.z));
            wideMinSpeed=min(wideMinSpeed,double(m.s));wideMaxSpeed=max(wideMaxSpeed,high);
        }
        int remaining=gap(m.a)-513*n;
        if(remaining<=0 && m.s>0){
            turn.take(-v,m,src,id,t);
            turnUpper=max(turnUpper,v);
        }
        if(v>=targetSpeed){
            minZ=min(minZ,m.z);minSpeed=min(minSpeed,m.s);
            minYaw=min(minYaw,m.a);maxYaw=max(maxYaw,m.a);
            fastestN=max(fastestN,n);
            minimumDeficit=min(minimumDeficit,remaining);
            canTurn+=remaining<=0;
            net.take(remaining,m,src,id,t);
            ready.take(d,m,src,id,t);
            yaw.take(gap(m.a),m,src,id,t);
            exact+=gap(m.a)==0;
            if(m.s*sn(m.a)<0&&m.s*cs(m.a)>0)west.take(d,m,src,id,t);
        }
        // Separate finite geometry check. No prepared states are passed in.
        // Check nearby drops and the fast drops within 2048 yaw units.
        if(d>600 && !(v>=targetSpeed && gap(m.a)<=2048))return;
        eligible++;
        for(int a=-8192;a<=57344;a+=8192)for(int b=-8192;b<=57344;b+=8192){
            M p=m;Flight flight;
            int f=flight.trace(p,a,b);
            trials++;probes+=flight.brushed>0;
            if(f==1033){
                lands++;
                hit.take(distance3(p),p,src+"@"+to_string(a)+":"+to_string(b),id,t+flight.ticks);
            }
        }
    }
    void print(string key)const{
        depart.report(key+"-drop-nearest");
        ready.report(key+"-speed-ceiling-allows-nearest");
        yaw.report(key+"-speed-ceiling-allows-best-facing");
        west.report(key+"-speed-ceiling-allows-west-positive-z");
        hit.report(key+"-sampled-landing");
        net.report(key+"-speed-allows-smallest-turn-deficit");
        turn.report(key+"-turn-allows-largest-positive-speed-ceiling");
        wideNet.report(key+"-relaxed-smallest-turn-deficit");
        wideTurn.report(key+"-relaxed-largest-positive-speed-ceiling");
        wideNearest.report(key+"-relaxed-nearest");
        cerr<<key<<" negative excluded "<<negatives<<" longest allowance "<<longest<<"\n"
            <<key<<" relaxed n "<<wideNet.n<<" minimum bin gap "<<wideGap<<" max updates "<<wideMaxN
            <<" smallest remaining yaw gap "<<wideResidual<<" surviving both "<<widePass
            <<" highest speed given turn "<<setprecision(12)<<wideTop<<" min Z "<<wideMinZ<<" min speed "
            <<wideMinSpeed<<" max speed ceiling "<<wideMaxSpeed<<" facing "<<wideMinYaw<<" .. "<<wideMaxYaw<<"\n";
        cerr<<key<<" speed-compatible min Z "<<setprecision(12)<<minZ
            <<" min speed "<<minSpeed<<" facing "<<minYaw<<" .. "<<maxYaw<<"\n";
        cerr<<key<<" max steering updates among fast "<<fastestN
            <<" smallest remaining yaw gap "<<minimumDeficit<<" surviving both "<<canTurn
            <<" highest speed ceiling with enough turn "<<setprecision(12)<<turnUpper<<"\n";
        cerr<<key<<" drops "<<depart.n<<" too low for target "<<low<<" speed allows "<<ready.n
            <<" including exact facing "<<exact<<" sampled drops "<<eligible
            <<" trajectories "<<trials<<" queried 1033 "<<probes<<" landed 1033 "<<lands<<"\n";
    }
};
void returns(){
    Scan s;
    auto r=readStarts();assert(r.size()==402571);
    for(auto &b:r){
        M m=b.m;
        for(int t=b.t+1;t<=3795&&abs(m.s)>=240;t++){
            int w=frame(m);
            if(w==-1)s.drop(m,b.src,b.id,t);
            if(w<0)break;
            double d=distance3(m);
            s.road.take(d,m,b.src,b.id,t);
            if(m.s>=targetSpeed)s.fast.take(d,m,b.src,b.id,t);
            if(m.f==1033)s.rail.take(d,m,b.src,b.id,t);
        }
    }
    assert(s.depart.n==217819);
    s.road.report("return-ground-nearest");s.fast.report("return-fast-ground-nearest");
    s.rail.report("return-ground-1033");
    s.print("return");
}
void highLip(){
    // turn-drop1191.cpp --high-lip, projections from six archives. Some
    // starts overlap one another and the return collection. Never add them.
    ifstream f("../high-lip/drops");assert(f);
    Scan s;int bank,batch,id,t,previous,last,earlier,q,w1191,w1190;M m;
    while(f>>bank>>batch>>id>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f
           >>previous>>last>>earlier>>q>>w1191>>w1190)
        s.drop(m,to_string(bank)+"/"+to_string(batch),id,t);
    assert(f.eof()&&s.depart.n);
    s.print("six");
}
}

int main(){
    ios::sync_with_stdio(false);
    init();
    float h;
    assert(floorAt(loX,targetY,loZ,h)==1033 && h==targetY);
    cout<<"subset,observations,source,id,sample,floor,x,y,z,speed,facing,abs_yaw_gap,distance_3d\n";
    direct();returns();highLip();
}
