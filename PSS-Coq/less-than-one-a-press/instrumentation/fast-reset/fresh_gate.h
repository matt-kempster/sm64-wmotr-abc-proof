// Test the action choice on the next poll of an ordinary ground trace.
// Grant the removal of FIRST_PERSON for this necessary-condition screen
// only. The controller is never credited with clearing it. Apply the
// usual two pre-action wall corrections before testing the floor angle.
struct SlideGate {
    long visits=0, butt=0, positive=0, west=0, fast=0, opposed=0;
    float maxV=0, maxWest=0;
    string example;
    void add(const Start &r,int t,const M &m,int f){
        visits++;
        if(abs(m.s)>=306)fast++;
        int diff=s16(ts[f].ang-m.a);
        if(diff<=-16384 || diff>=16384)return;
        butt++;
        if(m.s>0)positive++;
        float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
        if(vx<0)west++;
        if(m.s<0)opposed++;
        maxV=max(maxV,abs(m.s));
        if(-vx>maxWest || example.empty()){
            maxWest=-vx;
            ostringstream out;
            out<<setprecision(10)<<r.src<<" "<<r.id<<" poll "<<t
               <<" XZ "<<m.x<<" "<<m.z<<" speed "<<m.s<<" yaw "<<m.a
               <<" velocity "<<vx<<" "<<vz;
            example=out.str();
        }
    }
};
static map<int,SlideGate> gates;
static long inputRows=0;
static bool freshOnly=false;
static void gate(const Start &r,int t,M m){
    if(abs(m.s)<300 || m.x<300 || m.x>2400 || m.z> -4900 || m.z< -6600)return;
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    float h;
    int f=floorAt(m.x,m.y,m.z,h);
    if(f>=1507 && f<=1511)gates[f].add(r,t,m,f);
}
static void summary(){
    cout<<setprecision(9)<<"prefixes "<<inputRows<<"\n";
    for(auto &[f,a]:gates){
        cout<<"floor "<<f<<" normal "<<ts[f].ang<<" visits "<<a.visits
            <<" ge306 "<<a.fast<<" butt "<<a.butt<<" positive "<<a.positive
            <<" negative "<<a.opposed<<" west "<<a.west
            <<" peak "<<a.maxV<<" best vx "<<-a.maxWest<<"\n";
        if(!a.example.empty())cout<<a.example<<"\n";
    }
}
