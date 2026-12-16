// Screen controller prefixes without changing their declared motion.
#include "../late-1042/search/motion.h"

struct Follow {
    bool outer=false;
    int pair=0;
    int touches=0, last=0, quarters=0;
    float delta=0, rawX=0, rawZ=0, amount=0;
    double near=1e9;
    void step(int q,float x,float y,float z,int floor,float vx,float vz){
        outer=false;
        if(vx<0 && vz>0){
            double d=hypot(x-919.,z+5600.552);
            if(d<near){near=d; rawX=x; rawZ=z;}
        }
    }
    void touch(int q,float r,int w,float x,float z,float y){
        if(q && r==50 && outer && (w==1034 || w==1038))pair=w;
        outer=q && r==50 && w==903;
        touches++;last=w;quarters+=q!=0;
        const auto& t=ts[w];
        float distance=t.x*x+t.y*y+t.z*z+t.o;
        delta+=(r-distance)*(t.z+.4f*t.x);
        amount+=fabsf(r-distance);
    }
};

struct Range {
    long long count=0,fast=0;
    double best=-1e12;
    string row;
};
map<string, Range> stats;
struct Source {
    int n=-1,turns=0;
    M m{};
    bool had1192=false;
};

#ifdef CHECK_FACINGS
// Supply one facing after the turn or after one more neutral update.
// Keep the observed sign, speed and position. Run only through the
// updates with >=306 speed left. Select one heading per trig bin.
using Key=tuple<float,float,float,float>;
map<pair<int,int>,map<Key,M>> exits;
void checkFacings(){
    for(auto &[label,states]:exits){
        vector<M> points;
        for(auto &[key,m]:states)points.push_back(m);
        long long tries=0,hits=0,drops=0,steps=0;
        double best=1e9;
        #pragma omp parallel for schedule(dynamic,4) reduction(+:tries,hits,drops,steps) reduction(min:best)
        for(size_t i=0;i<points.size();++i){
            for(int h=-32768;h<32768;h+=16){
                M m=points[i];
                m.a=h;
                tries++;
                while(fabs(m.s)>=307){
                    Follow f;
                    int w=frame(m,f);
                    steps++;
                    if(f.pair)hits++;
                    if(w==-1)drops++;
                    best=min(best,f.near);
                    if(w<0)break;
                }
            }
        }
        cout<<"facings "<<label.first<<" delay "<<label.second<<" states "<<points.size()
            <<" trials "<<tries<<" updates "<<steps<<" pairs "<<hits<<" drops "<<drops
            <<" nearest "<<setprecision(10)<<best<<"\n";
    }
}
#endif

void run(string name,int id,M m,int start){
    Source first[2];
    bool had1192=false;
    for(int k=start+1;k<=3795 && fabs(m.s)>=240;k++){
        M prev=m;
        Follow f;
        int w=frame(m,f);
        if(f.pair)printf("PAIR %s %d %d 903-%d\n",name.c_str(),id,k,f.pair);
        for(int i=0;i<2;i++){
            auto &a=first[i];
            bool root=w==1190+i && a.n<0;
            if(root)a=Source{k,0,m,had1192};
            if(a.n<0 || k>a.n+24)continue;
            double speed=fabs(m.s),vx=m.s*sn(m.a),vz=m.s*cs(m.a);
            auto take=[&](const string& cat,double val){
                auto& s=stats[to_string(1190+i)+" "+cat];
                s.count++;
                if(speed>=306)s.fast++;
                if(val>s.best){
                    s.best=val;
                    ostringstream o;
                    o<<setprecision(10)<<name<<" "<<id<<" "<<a.n<<" "<<a.m.s<<" "<<a.m.a<<" "<<a.had1192
                     <<" "<<k<<" "<<w<<" "<<f.last<<" "<<a.turns<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a
                     <<" "<<vx<<" "<<vz<<" "<<f.delta<<" "<<f.rawX<<" "<<f.rawZ;
                    s.row=o.str();
                }
            };
            #ifdef CHECK_FACINGS
            if(speed>=307 && w>=0 && k-a.n<=1)
                exits[{1190+i,k-a.n}][{m.x,m.y,m.z,m.s}]=m;
            #endif
            if(root){
                take("first",speed);
                if(!had1192)take("skip1192",speed);
                if(vz>0 && vx<0)take("first_west",-vx);
                continue;
            }
            if(w>0){
                a.turns++;
                take("turn",speed);
                if(vx<0){
                    take("west",speed);
                    if(vz>0){
                        take("downwest",speed);
                        take("component",-vx);
                        if(vx<prev.s*sn(prev.a)){
                            take("more_west",speed);
                            if(prev.s*cs(prev.a)>0)take("both_down",speed);
                        }
                    }
                }
            }
            if(w==-1){
                take("freefall",speed);
                double d=hypot(m.x-919.,m.z+5600.552);
                take("fall_near",-d);
                if(d<=150)take("fall_150",speed);
            }
            if(f.touches)take("touch",speed);
            if(f.touches && speed>=306)take("fast_correction",f.amount);
            if(f.quarters)take("quarter_touch",speed);
            if(speed>=306)take("fast_horizontal",-(prev.s<0?prev.s+1:prev.s-1)*sn(prev.a));
            if(f.touches && f.delta>.01){
                take("gain",speed);
                take("largest",f.delta);
                if(speed>=306)take("large_fast",f.delta);
            }
            if(f.near<1e8){
                take("raw",-f.near);
                if(speed>=306)take("raw_fast",-f.near);
                if(a.turns>(w>0)){
                    take("later_raw",-f.near);
                    if(speed>=306)take("later_raw_fast",-f.near);
                }
                if(f.near<100)take("within100",speed);
                if(f.near<25)take("within25",speed);
                if(f.near<10)take("within10",speed);
            }
        }
        if(w==1192)had1192=true;
        if(w<0)break;
    }
}

int main(int argc,char** argv){
    init();
    for(int slot=1;slot<argc;slot++){
        string file=argv[slot];
        ifstream source(file);
        assert(source.good());
        string row,name;
        int i=0;
        while(getline(source,row)){
            istringstream s(row);
            M m{};
            int id,j,x,y,u,v,n;
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
                n=3611;
            }else if(file.find("/triple")!=string::npos || file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                n=3613;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s && (m.s==0 || fabs(m.s)>300));
            run(file,++i,m,n);
        }
        cout<<"batch "<<file<<" "<<i<<endl;
    }
    #ifdef CHECK_FACINGS
    checkFacings();
    #endif
    for(auto& [key,v]:stats)
        cout<<key<<" "<<v.count<<" "<<v.fast<<" "<<setprecision(10)<<v.best<<" "<<v.row<<"\n";
}
