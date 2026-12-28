// Starting rows are ACT_BUTT_SLIDE dispatches from JP braking, including
// slope acceleration already performed. Test the very slippery update.
#include "../late-1042/search/motion.h"
struct Row {
    M m;
    float vx,vy,vz;
    float endX,endY,endZ,endSpeed;
    double length;
    string plan;
};
struct Count {
    long long tests=0,negativeFast=0,positive=0,air=0,fastAir=0,missing=0,agree=0;
    int minAngle=32768;
    float greatestMagnitude=0;
};
void probe(const Row& r,int rel,float mag,Count& c){
    ++c.tests;
    M m=r.m;
    auto& t=ts[m.f];
    const float loss=mag*cs(rel)*.02f+.98f;
    float vx=r.vx,vz=r.vz;
    float initial=sqrtf(vx*vx+vz*vz);
    vx+=vz*mag*sn(rel)*.05f;
    vz-=vx*mag*sn(rel)*.05f;
    float changed=sqrtf(vx*vx+vz*vz);
    float a=10.f*sqrtf(t.x*t.x+t.z*t.z);
    vx=(vx*initial/changed+a*sn(t.ang))*loss;
    vz=(vz*initial/changed+a*cs(t.ang))*loss;
    const int faceDiff=abs(int(s16(m.a-angle(vz,vx))));
    c.minAngle=min(c.minAngle,faceDiff);
    bool backward=faceDiff>16384;
    // The 512-unit alignment moves oblique directions away from the
    // cutoff on their original side. Exact -16384 is unchanged.
    float speed=sqrtf(vx*vx+vz*vz)*(backward?-1:1);
    c.greatestMagnitude=max(c.greatestMagnitude,abs(speed));
    c.negativeFast+=speed< -303;
    c.positive+=speed>0;
    for(int q=1;q<=4;q++){
        float h;
        m.x+=ts[m.f].y*(vx*.25f);
        m.z+=ts[m.f].y*(vz*.25f);
        wall(m.x,m.y+30,m.z,24,q);
        wall(m.x,m.y+60,m.z,50,q);
        m.f=floorAt(m.x,m.y,m.z,h);
        if(!m.f){++c.missing;break;}
        if(m.y>h+100.f){
            if(!c.air)cout<<"air "<<r.plan<<" rel "<<rel<<" mag "<<mag<<" speed "<<speed<<"\n";
            ++c.air;
            c.fastAir+=speed>303;
            break;
        }
        m.y=h;
    }
    if(mag==0 && m.x==r.endX && m.y==r.endY && m.z==r.endZ && speed==r.endSpeed)
        ++c.agree;
}
int main(int argc,char**argv){
    init();
    if(argc!=2)return 2;
    ifstream src(argv[1]);assert(src);
    vector<Row> entries;
    string line;
    map<int,int> floors;
    while(getline(src,line)){
        Row r{};
        auto& m=r.m;
        istringstream row(line);
        row>>m.x>>m.y>>m.z>>m.s>>m.a>>r.vx>>r.vy>>r.vz>>r.endX>>r.endY>>r.endZ>>r.endSpeed>>r.length;
        assert(row && m.s<0 && r.vy==0.f);
        getline(row,r.plan);
        float h;
        m.f=floorAt(m.x,m.y,m.z,h);assert(m.f);
        ++floors[m.f];
        assert(m.s*sn(m.a)==r.vx && m.s*cs(m.a)==r.vz);
        entries.push_back(r);
    }
    Count count;
    for(const auto& r:entries)probe(r,0,0,count);
    cout<<"centered JP endpoint and speed match "<<count.agree<<" / "<<entries.size()<<endl;
    for(auto& [floor,total]:floors)cout<<floor<<"="<<total<<" ";
    cout<<endl;
    assert(count.agree==entries.size() && count.agree>0);
    for(const auto& r:entries){
        for(int a=0;a<65536;a+=16)probe(r,a,1.f,count);
        for(int a=0;a<65536;a+=512)
            for(float mag:{.25f,.5f,.75f})probe(r,a,mag,count);
    }
    cout<<setprecision(12)<<"trials "<<count.tests<<" below_negative_303 "<<count.negativeFast
        <<" positive "<<count.positive<<" minAngle "<<count.minAngle<<" peak "<<count.greatestMagnitude
        <<" drops "<<count.air<<" fastPositiveAir "<<count.fastAir<<" missing "<<count.missing<<endl;
}
