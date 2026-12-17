#include "../late-1042/search/motion.h"
struct Seen{
    bool prev=false; int pair=0;
    void step(int q,float x,float y,float z,int f,float vx,float vz){prev=false;}
    void touch(int q,float r,int w,float,float,float){
        if(prev && q && r==50 && (w==1034||w==1038))pair=w;
        prev=q && r==50 && w==903;
    }
};

struct Record{
    long count=0;
    double value=-1e6;
    string row;
};
map<string,Record> best;
map<int,int> yaws;

void inspect(int id,string kind,int n,M m){
    int last=0,hop=0;
    bool arrived=false,any=false,west=false;
    double speed=-m.s+1;
    for(int k=n+1;k<=3750 && abs(m.s)>=260;k++){
        Seen obs;
        int wall=frame(m,obs);
        if(obs.pair)cout<<"pair "<<id<<" "<<k<<" "<<obs.pair<<"\n";
        if(wall>0) last=wall;
        if(wall==1184 && m.s>0){
            arrived=true; hop=k;
            yaws[m.a]++;
        }
        double vx=m.s*sn(m.a),vz=m.s*cs(m.a);
        double d=hypot(m.x-1220.09,m.z+5667.73);
        double d79=hypot(m.x-1294.105225,m.z+5689.020508);
        double dv=hypot(vx-316.33*sn(-14000),vz-316.33*cs(-14000));
        auto take=[&](string label,double score){
            auto& rec=best[label];
            ++rec.count;
            if(score<=rec.value)return;
            rec.value=score;
            ostringstream o;
            o<<setprecision(10)<<id<<" "<<kind<<" "<<n<<" "<<speed<<" "<<k<<" "<<last<<" "<<hop
             <<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<d<<" "<<dv;
            rec.row=o.str();
        };
        if(wall<0){
            if(wall==-1 && arrived)take("air84",-d);
            break;
        }
        if(wall==1184 && m.s>0){
            take("turn84",m.s);
            take("tap84",speed);
        }
        if(m.x<0||m.x>3000||m.z<-7400||m.z>-4200) continue;
        if(!any){
            take("entered",abs(m.s));
            any=true;
        }
        if(m.s>0){
            take("positive",-d);
            if(m.s>=306){
                take("fast",-d);
                take("fast79",-d79);
            }
            if(arrived){
                take("positive84",-d);
                if(m.s>=306)take("fast84",-d);
                if(last==1184 && m.s>=306)take("direct84",-d);
                if(wall==1184)take("new84",m.s);
            }
            if(m.a>=-16384&&m.a<=-11000)take("angle",m.s);
        }
        if(vx<0&&vz>0){
            if(!west){
                take("pathsWest",abs(m.s));
                west=true;
            }
            if(wall>0){
                take("turnWest",abs(m.s));
                if(arrived)take("turnWest84",abs(m.s));
                if(m.s>0)take("turnWestPositive",m.s);
            }
            if(abs(m.s)>=306)take("fastwest",-d);
            if(m.s>=306)take("positivewest",-d);
            if(arrived){
                take("west84",-d);
                if(abs(m.s)>=306) take("fastwest84",-d);
            }
        }
    }
}
void readfile(string file){
    ifstream input(file);
    assert(input.good());
    string line;
    int count=0;
    while(getline(input,line)){
        istringstream in(line);
        int id,j,x,y,u,v,n;
        string name;
        M m{};
        in>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
        ++count;
        assert(in && id==count && m.s<-340);
        inspect(id,name,n,m);
    }
    cout<<"batch "<<file<<" "<<count<<"\n";
    for(auto [yaw,c]:yaws)cout<<"1184 "<<yaw<<" "<<c<<"\n";
    for(auto& [name,rec]:best)
        cout<<setprecision(10)<<name<<" "<<rec.count<<" "<<rec.value<<" "<<rec.row<<"\n";
    best.clear(); yaws.clear();
}
void assist(){
    int hits=0,good=0;
    for(int i=0;i<=65*128;i++){
        for(int a=-15424;a<=-12000;a+=16){
            M m{1897.1754150390625,-2253.100830078125,-5805.82177734375,295+i/128.f,a,1507};
            for(int j=1;j<=5;j++){
                Seen f;
                int w=frame(m,f);
                if(f.pair){
                    hits++;
                    if(w==-1 && m.x>=919){
                        cout<<setprecision(10)<<"trial "<<i<<" "<<a<<" "<<j<<" "<<f.pair<<" "<<m.x<<" "<<m.z<<" "<<m.s<<"\n";good++;
                    }
                }
                if(w)break;
            }
        }
    }
    cout<<hits<<" "<<good<<endl;
}
int main(int argc,char **argv){
    init();
    if(argc==2 && string(argv[1])=="--assisted"){assist();return 0;}
    if(argc>1){
        for(int i=1;i<argc;i++) readfile(argv[i]);
        return 0;
    }
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=330*32;i<=384*32;i++){
        float s=-i/32.f;
        map<int,int> turns,spots,all;
        int pairs=0;
        double best=1e5, bx=0;
        for(int x=-6930;x<=-5780;x+=2){
            M m{float(x),-4587,6475,s,0,1795};
            bool seen=false;
            int last=0;
            for(int j=1;j<=104 && abs(m.s)>=275;j++){
                Seen obs;
                int w=frame(m,obs);
                pairs+=!!obs.pair;
                if(w<0)break;
                if(w)last=w;
                if(w==1184 && m.s>0){turns[m.a]++;seen=true;}
                if(m.x<400||m.x>2600||m.z<-7300||m.z>-4600||abs(m.s)<306)continue;
                if(m.s*sn(m.a)<0 && m.s*cs(m.a)>0){
                    double err=hypot(m.x-1220.09,m.z+5667.73);
                    if(err<best){best=err;bx=x;}
                    all[last]++;
                    if(seen)spots[last]++;
                }
            }
        }
        #pragma omp critical
        {
            cout<<i<<" "<<best<<" "<<bx<<" "<<pairs;
            for(auto [h,c]:turns)cout<<" a"<<h<<":"<<c;
            for(auto [h,c]:spots)cout<<" s"<<h<<":"<<c;
            for(auto [h,c]:all)cout<<" w"<<h<<":"<<c;
            cout<<endl;
        }
    }
}
