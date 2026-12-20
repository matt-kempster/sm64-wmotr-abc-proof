// Uninterrupted deceleration, first drop anywhere. Uses the existing static
// PSS ground model. No imposed heading, speed, or particular turning wall.
#include "../late-1042/search/motion.h"

struct Trace {
    int q=0,from=0,previous=0,pair=0;
    int touches=0,lastWall=0;
    void step(int i,float,float,float,int f,float,float) {
        q=i;from=f;previous=0;touches=lastWall=0;
    }
    void touch(int,float r,int id,float,float,float) {
        if(!q || r!=50)return;
        if(previous==903 && (id==1034 || id==1038)) pair=id;
        if(++touches<=4)lastWall=id;
        previous=id;
    }
};

struct Totals {
    long high=0,high300=0,high306=0,fast=0,approach=0;
    double top=-1e5, angle=181,closest=1e6,highest=-1e6;
    long rows=0,drops=0,pairs=0,blocked=0;
    void run(int batch,int id,int start,M m){
        ++rows;
        vector<int> turns;
        for(int t=start+1;t<=3795 && fabsf(m.s)>=240;t++){
            Trace z;
            int w=frame(m,z);
            if(z.pair) ++pairs;
            if(w==-1){
                ++drops;
                double dx=919.-m.x,dz=-5600.-m.z, vx=m.s*sn(m.a),vz=m.s*cs(m.a);
                double a=atan2(fabs(vx*dz-vz*dx),vx*dx+vz*dz);
                double d=hypot(dx,dz);
                double miss=d*sin(min(acos(-1.)*.5,max(0.,a-acos(-1.)/90)));
                if(fabsf(m.s)>=306.f){
                    fast++;
                    highest=max(highest,double(m.y));
                }
                if(m.y>=-2447.f){
                    high++;top=max(top,fabs(double(m.s)));
                    if(fabsf(m.s)>=306.f)high306++;
                    if(fabsf(m.s)>=300.f){
                        high300++;approach+=a<acos(-1.)/2;
                        angle=min(angle,a*180/acos(-1.));
                    }
                    closest=min(closest,d);
                }
                // In walk mode keep just the promising rows for replay.
                if(batch>=12 && !(d<1500 || (m.y>=-2447 &&
                   (a<acos(-1.)/2 || fabsf(m.s)>=303)) ||
                   (fabsf(m.s)>=306 && !turns.empty() && a<1.1)))break;
                if(batch>=12) {
                    #pragma omp critical
                    {
                        print(batch,id,t,m,z,vx,vz,a,d,miss,turns);
                    }
                } else print(batch,id,t,m,z,vx,vz,a,d,miss,turns);
                break;
            }
            if(w<0){++blocked;break;}
            if(w)turns.push_back(w);
        }
    }
    void print(int batch,int id,int t,const M&m,const Trace &z,double vx,double vz,
               double a,double d,double miss,const vector<int>&turns){
                cout<<batch<<" "<<id<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "
                    <<m.s<<" "<<m.a<<" "<<m.f<<" "<<z.from<<" "<<z.q<<" "
                    <<vx<<" "<<vz<<" "<<a*180/acos(-1.)<<" "<<d<<" "<<miss;
                for(int turn:turns)cout<<" "<<turn;
                cout<<"\n";
    }
    void merge(const Totals &o){
        rows+=o.rows;drops+=o.drops;pairs+=o.pairs;blocked+=o.blocked;
        high+=o.high;high300+=o.high300;high306+=o.high306;fast+=o.fast;approach+=o.approach;
        angle=min(angle,o.angle);closest=min(closest,o.closest);
        top=max(top,o.top);highest=max(highest,o.highest);
    }
    void finish()const{
        cerr<<setprecision(10)<<"fast "<<fast<<" highest "<<highest<<" high "<<high<<" top "<<top
            <<" closest "<<closest<<" high306 "<<high306<<" high300 "<<high300<<" approaching "<<approach
            <<" angle "<<angle<<"\n";
        cerr<<"starts "<<rows<<" drops "<<drops<<" paired updates "<<pairs
            <<" unsupported "<<blocked<<" cutoff "<<(rows-drops-blocked)<<"\n";
    }
};

// Use one raw stick for every distinct last walking yaw at a recorded
// pre-walk pose. Retain the low four bits for the later reflections.
struct Prefix { int i,t;M m;int cam; };
struct Stick { int a,x,y; };
void walks(const char*paths,const char*angles){
    ifstream p(paths),a(angles);
    vector<Prefix> seeds;
    Prefix b;
    while(p>>b.i>>b.t>>b.m.x>>b.m.y>>b.m.z>>b.m.s>>b.m.a>>b.m.f>>b.cam)
        seeds.push_back(b);
    vector<Stick> inputs;
    Stick u;
    while(a>>u.a>>u.x>>u.y)inputs.push_back(u);
    assert(inputs.size()==7784 && !seeds.empty());
    Totals summary;
    long tested=0,reset=0;
    #pragma omp parallel reduction(+:tested,reset)
    {
        Totals local;
        #pragma omp for schedule(dynamic,2)
        for(int j=0;j<(int)seeds.size();j++){
            Prefix row=seeds[j];
            bool seen[4097]={};
            for(auto v:inputs){
                int delta=clamp(int(s16(v.a+row.cam-row.m.a)),-2048,2048);
                if(seen[delta+2048])continue;
                seen[delta+2048]=true;
                tested++;
                M m=row.m;
                m.a=s16(m.a+delta);
                // Reuse frame's movement, cancel its +1 speed update for the
                // walk, and replace its wall response with the saved wall yaw.
                float speed=m.s+1.1f;
                m.s=speed-1.f;
                Trace z;
                int hit=frame(m,z);
                if((hit!=0 && hit!=-3) || ts[m.f].y<.9998477f)continue;
                assert(m.s==speed && speed<0);
                if(hit==-3){
                    const int normal=ts[z.lastWall].ang;
                    if(abs(int(s16(normal-m.a)))<0x71c8){
                        m.a=s16(normal+32768);reset++;
                    }
                }
                // Encode the signed raw stick as bytes, not the desired yaw.
                local.run(12+row.i, (v.x+128)*256+v.y+128, row.t+1,m);
            }
        }
        #pragma omp critical
        summary.merge(local);
    }
    cerr<<"prefixes "<<seeds.size()<<" distinct stick outcomes "<<tested<<" resets "<<reset<<"\n";
    summary.finish();
}
int main(int argc,char **argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();cout<<setprecision(10);
    if(argc==3){walks(argv[1],argv[2]);return 0;}
    assert(argc==1);
    Totals stats;
    int batch,id,t;M m;
    while(cin>>batch>>id>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)
        stats.run(batch,id,t,m);
    stats.finish();
}
