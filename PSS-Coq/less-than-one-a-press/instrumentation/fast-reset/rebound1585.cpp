// Start only at JP controller exits exported by arch_edge.screen.
// Ideal angles for screening. Selected paths go back through the JP controls.
#define PSS_RORY_FLIGHT_LIBRARY
#include "rory-archive/flight.cpp"
struct Start {int n,x,y,a,t,b,ground,age,rail; M m;};
struct Plan {int a,t,b,end;};
struct Result {
    Air f;
    M bounce{};
    float gap=-1e5f;
    int rc=0;
    ZCorrections z[2];
};
int guide(int a,int goal,int limit){
    int delta=s16(goal-a);
    if (delta>=512*sn(limit))return limit;
    if (delta<=-512)return -16384;
    return lround(asin(delta/512.)*(32768./acos(-1.)));
}
Result run(M start,Plan p){
    Result r{};
    Air &f=r.f;
    f.m=start;
    while(f.n<55){
        int rel=f.n<p.t?p.a:guide(f.m.a,p.end,p.b);
        int rc=f.update(rel,&r.z[f.b!=0]);
        if(rc==1){
            // perform_air_step applies gravity before the rebound assignment.
            f.vy=min(37.5f,f.vy+2);
            r.bounce=f.m;
        }else if(rc){
            r.rc=rc;break;
        }
        if(f.n>=30&&f.m.f!=1653&&f.m.f!=1652)
            r.gap=max(r.gap,f.m.y-f.fh);
    }
    return r;
}
struct Record {float score=-1e9;Plan p{};Result r{};};
struct Summary {
    map<string,Record> best;
    double peaks[2][2]{};
    map<tuple<int,int,int>,long> counts;
    void add(M start,Plan p){
        Result r=run(start,p);
        auto &f=r.f;
        ++counts[{f.ph,f.b,r.rc}];
        for(int leg=0;leg<2;leg++){
            peaks[0][leg]=max(peaks[0][leg],r.z[leg].peak);
            if(f.ph==1585&&r.rc==-3)peaks[1][leg]=max(peaks[1][leg],r.z[leg].peak);
        }
        if(r.rc!=-3||!f.b||f.m.z<0)return;
        auto save=[&](string cat,float score){
            auto &k=best[cat];
            if(k.score<score)k={score,p,r};
        };
        save("distance",f.m.z);
        save("stair",-hypot(f.m.z-5117, max({0.f,-6588-f.m.x,f.m.x+6178})));
        if(f.m.x>=-6588&&f.m.x<=-6178)save("aligned",f.m.z);
        save("clearance",r.gap);
        if(f.ph==1585) {
            save("highest",r.bounce.y);
            save("latest",r.bounce.z);
            save("move"+to_string(f.b),f.m.z);
        }else save("other",f.m.z);
    }
};
int main(){
    init();
    vector<Start> rows;
    Start u;auto &m=u.m;
    while(cin>>u.n>>u.x>>u.y>>u.a>>u.t>>u.b>>u.ground>>u.age>>u.rail
             >>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)rows.push_back(u);
    assert(rows.size()==186);
    vector<Summary> search(rows.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int id=0;id<(int)rows.size();id++){
        auto &out=search[id];
        auto start=rows[id].m;
        // Broad search, including left turns and turning past due west.
        for(int a=-16384;a<49152;a+=512)
            for(int t:{5,10,15,20,25})
                for(int h:{0,1024})out.add(start,{a,t,16384,h});
        // Front-load the turn, ease off before straightening in the tunnel.
        for(int a=8192;a<=16384;a+=512)
            for(int t=2;t<=16;t+=2)
                for(int b=4096;b<=16384;b+=1024)
                    for(int h:{0,512,768,1024})out.add(start,{a,t,b,h});
    }
    map<tuple<int,int,int>,long> counts;
    cout<<setprecision(10);
    for(int id=0;id<(int)rows.size();id++){
        auto &out=search[id];
        for(auto &[k,c]:out.counts)counts[k]+=c;
        for(auto &[name,e]:out.best){
            auto &r=e.r;auto &f=r.f;
            cout<<id<<" "<<name<<" "<<e.score<<" "<<e.p.a<<" "<<e.p.t<<" "<<e.p.b<<" "<<e.p.end
                <<" "<<f.ph<<" "<<f.b<<" "<<r.bounce.y<<" "<<r.bounce.z<<" "<<f.n<<" "<<f.m.f
                <<" "<<f.m.x<<" "<<f.m.z<<" "<<f.m.s<<" "<<r.gap<<'\n';
        }
    }
    for(int i=0;i<2;i++)for(int leg=0;leg<2;leg++){
        double peak=0;
        for(auto &out:search)peak=max(peak,out.peaks[i][leg]);
        cerr<<(i?"1585-landing":"all")<<" "<<leg<<" "<<setprecision(12)<<peak<<'\n';
    }
    for(auto &[k,c]:counts){auto &[b,age,status]=k;cerr<<b<<" "<<age<<" "<<status<<" "<<c<<'\n';}
}
