// Trace neutral motion first. In sweep() supply speed or yaw separately.
// See positive-join.md for the input file formats and movement limits.
#include "../late-1042/search/motion.h"

struct Follow {
    bool outer=false;
    int pair=0;
    void step(int,float,float,float,int,float,float){outer=false;}
    void touch(int q,float r,int w,float,float,float){
        if(q && r==50 && outer && (w==1034 || w==1038))pair=w;
        outer=q && r==50 && w==903;
    }
};

constexpr double X=1294.105224609375,Z=-5689.0205078125,S=315.683746337890625;
constexpr int A=-13952;
struct Result{long n=0;double val=-1e8;string row;};
map<string,Result> stats;
struct Root {string file;int id,k,last;M m;};
map<tuple<float,float,float,float>,Root> roots;
map<tuple<float,float,float,int>,Root> byAngle;
void varySpeed(){
    vector<Root> v;
    for(auto &kv:byAngle)v.push_back(kv.second);
    long trials=0,hits=0,good=0;
    #pragma omp parallel for schedule(dynamic,8) reduction(+:trials,hits,good)
    for(size_t i=0;i<v.size();i++){
        auto &r=v[i];auto p=r.m;
        for(int j=0;j<=48*64;++j){
            M m=p;
            m.s=306+j/64.f;
            trials++;
            for(int k=1;k<=7;k++){
                Follow f;
                int w=frame(m,f);
                if(f.pair){
                    hits++;
                    if(w==-1&&m.x>=919){
                        good++;
                        #pragma omp critical
                        {
                            cout<<setprecision(10)<<"speed "<<r.file<<" "<<r.id<<" "<<r.k<<" "<<r.last<<" "<<p.x<<" "<<p.z<<" "<<p.s<<" "<<p.a<<" "<<306+j/64.f<<" "<<k<<" "<<f.pair<<" "<<m.x<<" "<<m.z<<" "<<m.s<<endl;
                        }
                    }
                }
                if(w)break;
            }
        }
    }
    cout<<"directions "<<v.size()<<" trials "<<trials<<" pairs "<<hits<<" good "<<good<<endl;
}
void sweep(){
    vector<Root> v;
    for(auto &kv:roots)v.push_back(kv.second);
    long trials=0,all=0,hits=0,good=0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:trials,all,hits,good)
    for(size_t i=0;i<v.size();i++){
        auto &r=v[i];auto p=r.m;
        int dir=angle(-5600.3f-p.z,919.f-p.x);
        for(int j=-40;j<=40;j++){
            M m=p;
            m.a=s16((dir&~15)+16*j);
            trials++;
            for(int k=1;k<=7 && m.s>=306;k++){
                Follow f;
                int w=frame(m,f);
                all++;
                if(f.pair){
                    hits++;
                    if(w==-1&&m.x>=919){
                        good++;
                        #pragma omp critical
                        {
                            cout<<setprecision(10)<<"hit "<<r.file<<" "<<r.id<<" "<<r.k<<" "<<r.last<<" "<<p.x<<" "<<p.z<<" "<<p.s<<" "<<p.a<<" "<<s16((dir&~15)+16*j)<<" "<<k<<" "<<f.pair<<" "<<m.x<<" "<<m.z<<" "<<m.s<<endl;
                        }
                    }
                }
                if(w)break;
            }
        }
    }
    cout<<"states "<<v.size()<<" trials "<<trials<<" updates "<<all<<" pairs "<<hits<<" good "<<good<<endl;
}
void run(string name,int id,M m,int start){
    int last=0;
    bool via91=false,via38=false,via92=false;
    for(int k=start+1;k<=3730 && fabs(m.s)>=280;k++){
        Follow f;
        int w=frame(m,f);
        if(f.pair)cout<<"PAIR "<<name<<" "<<id<<" "<<k<<" "<<f.pair<<endl;
        if(w<0)break;
        if(w)last=w;
        via91|=w==1191;
        via38|=w==1038;
        via92|=w==1192;
        if(m.z>-4200||m.z< -7400||m.x<0||m.x>3000) continue;
        double d=hypot(m.x-X,m.z-Z),vx=m.s*sn(m.a),vz=m.s*cs(m.a);
        double dv=hypot(vx-S*sn(A),vz-S*cs(A));
        auto take=[&](string s,double val){
            auto &p=stats[s];p.n++;
            if(val>p.val){
                p.val=val;
                ostringstream o;
                o<<setprecision(10)<<name<<" "<<id<<" "<<k<<" "<<last<<" "<<via92<<via38<<via91
                 <<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<d<<" "<<dv;
                p.row=o.str();
            }
        };
        if(via91)continue;
        if(k==3679&&m.s>0)take("at3679",-d);
        if(k==3679&&m.s>=S)take("fast3679",-d);
        if(m.s>=306&&m.x>=993&&m.z<=-5614&&m.x<=2450&&m.z>=-6400)
            roots.emplace(make_tuple(m.x,m.y,m.z,m.s),Root{name,id,k,last,m});
        if(m.s>0&&m.x>=993&&m.z<=-5614&&m.x<=2450&&m.z>=-6400&&m.a>=-16384&&m.a<=-11000)
            byAngle.emplace(make_tuple(m.x,m.y,m.z,m.a),Root{name,id,k,last,m});
        take("any",-d);
        if(m.s>=0){
           take("positive",-d);
           take("pos_dv",-hypot(d,dv));
           if(m.s>=306)take("fast",-d);
           if(m.s>=S)take("enough",-d);
           if(vx<0&&vz>0){
               take("west",-d);
               if(m.s>=306)take("fastwest",-d);
               if(m.s>=S)take("highwest",-d);
               if(d<200)take("closewest",m.s);
           }
           if(last==1184)take("after84",-d);
           if(w==1038)take("turn38",m.s);
           if(via38&&m.s>306)take("after38",-d);
           if(!via38)take("before38",-d);
           if(d<100)take("closepos",m.s);
        }
        if(fabs(m.s)>=306)take("anyfast",-d);
        if(fabs(m.s)>=S)take("anyhigh",-d);
        if(vx<0&&vz>0&&fabs(m.s)>=306)take("bothwest",-d);
        if(via92&&!via38&&fabs(m.s)>=306)take("via92",-d);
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
    varySpeed();
    sweep();
    for(auto &[k,p]:stats)cout<<k<<" "<<p.n<<" "<<setprecision(10)<<p.val<<" "<<p.row<<endl;
}
