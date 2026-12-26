// Reach the end face from wall 890. Starts come from JP controller walks.
// This is a search over inputs to replay. Counts include overlapping prefixes.
#define main prior_survey
#include "rory_approach.cpp"
#undef main

struct Contact {
    int prev=0,rad=0,stepid=0;
    bool pair24=false,pair50=false,endface=false,side=false;
    void step(int q,float,float,float,int,float,float) {prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if (q && id==1050 && prev==894 && stepid==q && rad==r){
            if (r==24) pair24=true; else pair50=true;
        }
        endface|=id==894;
        side|=id==1050;
        prev=id; rad=int(r); stepid=q;
    }
};

struct Key { int i,x,y; };
struct Best {
    long long n=0;
    double val=-1e10;
    string row;
    void add(double score, const Key &key,int t,int last,int through,M a,M b,int w){
        n++;
        if(score < val) return;
        ostringstream o;
        o<<key.i<<" "<<key.x<<" "<<key.y<<" "<<t<<" "<<last<<" "<<through<<" "<<w;
        for(auto m : {a,b})o<<setprecision(12)<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f;
        if(score>val||o.str()<row) {row=o.str();val=score;}
    }
    void merge(const Best &other){
        n+=other.n;
        if(other.val>val || (other.val==val&&other.row<row)) {val=other.val;row=other.row;}
    }
};
struct Sum {
    long long first=0,hit=0,both=0;
    map<string,Best> best;
    void merge(const Sum &o){
        first+=o.first;hit+=o.hit;both+=o.both;
        for(auto &b:o.best)best[b.first].merge(b.second);
    }
    void write(){
        cerr<<"starts "<<first<<" via890 "<<hit<<" via1188then890 "<<both<<"\n";
        for(auto &v:best) cout<<v.first<<" "<<v.second.n<<" "<<setprecision(12)<<v.second.val<<" "<<v.second.row<<"\n";
    }
};

void test(Key k,int start,M m,Sum& r){
    r.first++;
    int last=0,through=0;
    bool via=false,seen=false,paired=false;
    M turn=m;
    for(int t=start+1;t<=3795&&fabsf(m.s)>=235;t++){
        Contact p;
        int w=frame(m,p);
        if(w==-2||w==-3)break;
        float s=fabsf(m.s);
        auto note=[&](const string& label,double score){
            r.best[label].add(score,k,t,last,through,turn,m,w);
        };
        if (w==890) {
            if(!seen){seen=true;r.hit++;}
            if(via&&!through){through=t;r.both++;}
            turn=m;
            note("turn",s);
            if (m.s*cs(m.a)<0)note("downOut",s);
        }
        if(p.pair24||p.pair50){
            note("allPair",s);
            if (w>=0)note("allStay",s);
            if (p.pair50)note("upper",s);
            if (paired)note("repeat",s);
            paired=true;
        }
        if(w==894||w==1690)note("turnEnd",s);
        if((m.f==1541||m.f==1220)&&m.s*cs(m.a)<0)note("downRoad",s);
        if(last==890){
            if(p.endface)note("end",s);
            if(w>=0 && m.f==1541) {
                note("road",s);
                note("corner",-hypot(m.x-1479.9991,m.z+2786.1646));
                if(s>=288)note("fastCorner",-hypot(m.x-1479.9991,m.z+2786.1646));
            }
            if(p.pair24||p.pair50){
                note(w==-1?"drop":"stay",s);
                if(through)note(w==-1?"drop1188":"stay1188",s);
                if(w>=0) {
                    note(m.s>0?"positive":"negative",s);
                    note("smallVZ",-m.s*cs(m.a));
                    if(abs(int(s16(m.a)))<0x2aaa||abs(int(s16(m.a)))>0x5555)
                        note("incidence",s);
                    M a=m; Contact q; int z=frame(a,q);
                    if(z>=0)note("follow",s);
                    if(q.pair24||q.pair50) note("pairAgain",s);
                }
            }
        }
        if(w<0)break;
        if(w==1188)via=true;
        if(w)last=w;
    }
}

int main(int argc,char**argv){
    assert(argc==3);
    init();
    string mode=argv[1];
    ifstream input(argv[2]),lookup("../joint3603/angles");
    Stick raw;vector<Stick> sticks;
    while(lookup>>raw.a>>raw.x>>raw.y) sticks.push_back(raw);
    assert(sticks.size()==7784);
    struct Entry {int i,t,a,b,cam; M m;};
    vector<Entry> rows;
    Entry r={};
    if(mode=="landing"){
        while(input>>r.a>>r.b>>r.m.x>>r.m.y>>r.m.z>>r.m.s>>r.cam>>r.m.f){
            r.i=rows.size()+1;r.t=3606;r.m.a=-32768;
            assert(r.m.f==1795 && r.m.y==-4587 && r.m.z<=6475 && r.m.z>6400);
            rows.push_back(r);
        }
    }else if(mode=="walk"){
        while(input>>r.i>>r.t>>r.m.x>>r.m.y>>r.m.z>>r.m.s>>r.m.a>>r.m.f>>r.cam)rows.push_back(r);
    }else if(mode=="ready"){
        while(input>>r.i>>r.a>>r.t>>r.m.x>>r.m.y>>r.m.z>>r.m.s>>r.m.a>>r.m.f)rows.push_back(r);
    }
    assert(!rows.empty());
    Sum total;
    #pragma omp parallel
    {
        Sum ls;
        #pragma omp for schedule(dynamic,4)
        for(int i=0;i<(int)rows.size();++i){
            const auto &p=rows[i];
            if(mode=="ready"){
                test({p.i,p.a,0},p.t,p.m,ls);
                continue;
            }
            bool bins[4096]={},angles[4097]={};
            for(auto k:sticks){
                M m=p.m;
                int delta=clamp(int(s16(k.a+p.cam-m.a)),-2048,2048);
                if(angles[delta+2048])continue;
                angles[delta+2048]=true;
                int yaw=s16(m.a+delta);
                if(mode=="landing"){
                    int bin=uint16_t(yaw)>>4;
                    if(bins[bin])continue;
                    bins[bin]=true;
                    m.s+=1.1f;
                    float dx=m.s*sn(yaw)*.25f;
                    for(int j=0;j<4;j++)m.x+=dx;
                    m.z=6475;m.a=0;m.f=1795;
                }else{
                    m.a=yaw;
                    m.s=(m.s+1.1f)-1.f;
                    Track z; int h=frame(m,z);
                    if((h!=0&&h!=-3)||ts[m.f].y<.9998477f)continue;
                    if(h==-3 && abs(int(s16(ts[z.last].ang-m.a)))<0x71c8)m.a=s16(ts[z.last].ang+32768);
                }
                test({p.i,k.x,k.y},p.t+1,m,ls);
            }
        }
        #pragma omp critical
        total.merge(ls);
    }
    total.write();
}
