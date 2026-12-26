// Recompute the supported flat final walks from turn_before_drop.py as in drop_direction.cpp.
// Use -ffp-contract=off with the JP trig tables in the workspace.
#include "../late-1042/search/motion.h"
struct Prefix { int i,t; M m; int cam; };
struct Stick { int a,x,y; };
struct Track {
    int last=0,n=0;
    void step(int,float,float,float,int,float,float){n=last=0;}
    void touch(int q,float r,int id,float,float,float){
        if(q && r==50 && ++n<=4)last=id;
    }
};
struct Seed {int batch,id,t; M m;};

vector<Seed> inputs(){
    vector<Seed> out;
    Seed b;
    for(string name:{"../bend1200/bank","../bend1200/aim","../fixed-r/held.starts"}){
        ifstream f(name);
        M &m=b.m;
        while(f>>b.batch>>b.id>>b.t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)out.push_back(b);
    }
    cerr<<"archive "<<out.size()<<"\n";
    ifstream p("../drop-direction/seeds"),a("../joint3603/angles");
    Prefix row;
    vector<Stick> sticks;
    Stick u;
    while(a>>u.a>>u.x>>u.y)sticks.push_back(u);
    assert(sticks.size()==7784);
    M &before=row.m;
    while(p>>row.i>>row.t>>before.x>>before.y>>before.z>>before.s>>before.a>>before.f>>row.cam){
        bool seen[4097]={};
        for(auto v:sticks){
            int delta=clamp(int(s16(v.a+row.cam-before.a)),-2048,2048);
            if(seen[delta+2048])continue;
            seen[delta+2048]=true;
            M m=before;
            m.a=s16(m.a+delta);
            float speed=m.s+1.1f;
            m.s=speed-1.f;
            Track z;
            int hit=frame(m,z);
            if((hit!=0 && hit!=-3) || ts[m.f].y<.9998477f)continue;
            assert(m.s==speed && speed<0);
            if(hit==-3 && abs(int(s16(ts[z.last].ang-m.a)))<0x71c8)
                m.a=s16(ts[z.last].ang+32768);
            out.push_back({12+row.i,(v.x+128)*256+v.y+128,row.t+1,m});
        }
    }
    cerr<<"total "<<out.size()<<"\n";
    return out;
}

struct Pin {
    int lower=0, upper=0, fixed=0, prev=0,rad=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if(prev==894 && rad==r && id==1050){
            if(!q) ++fixed;
            else if(r==24)++lower;
            else ++upper;
        }
        rad=r; prev=id;
    }
};
int main(){
    init();
    auto seeds=inputs();
    float h;
    int floor=floorAt(1998.169677734375f,-1895.657470703125f,-2315.4619140625f,h);
    cerr<<setprecision(14)<<"terrain "<<floor<<" "<<h<<"\n";
    assert(floor==1541 && h==-1895.611328125f);
    int fast=0,all=0,drop=0,supported=0;
    #pragma omp parallel reduction(+:fast,all,drop,supported)
    {
        ostringstream out; out<<setprecision(11);
        #pragma omp for schedule(dynamic,64)
        for(int j=0;j<(int)seeds.size();++j){
            auto b=seeds[j];
            M m=b.m;
            vector<int> turns;
            bool entered=false,newfast=false,loggedDrop=false;
            for(int t=b.t+1;t<=3795 && fabsf(m.s)>=240;t++){
                M prev=m;
                Pin pin; int w=frame(m,pin);
                if(w>0)turns.push_back(w);
                if(w==-2 || w==-3)break;
                bool road=m.f==1220||m.f==1541;
                bool air=w==-1 && (prev.f==1220 || prev.f==1541 || (abs(m.x-1998)<820 && abs(m.z+2315)<740));
                if(road||air||pin.fixed||pin.lower||pin.upper){
                    if(road && w>=0){
                        entered=true;
                        supported++;
                        newfast|=abs(m.s)>=295.79998779296875f;
                    }
                    loggedDrop|=air;
                    out<<b.batch<<" "<<b.id<<" "<<t<<" "<<w<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<prev.f<<" "<<s16(m.a+(m.s<0?32768:0))<<" "<<abs(int(s16(m.a+(m.s<0?32768:0)+24075)));
                    out<<" "<<pin.fixed<<" "<<pin.lower<<" "<<pin.upper;
                    for(int wall:turns)out<<" "<<wall;
                    out<<"\n";
                }
                if(w==-1)break;
            }
            fast+=newfast;all+=entered;drop+=loggedDrop;
            if(out.tellp()>500000){
                #pragma omp critical
                cout<<out.str();
                out.str("");out.clear();
            }
        }
        #pragma omp critical
        cout<<out.str();
    }
    cerr<<"grounded visits "<<supported<<" starts "<<all<<" fast starts "<<fast<<" nearby drops "<<drop<<"\n";
}
