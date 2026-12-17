// Screen only the fast, continuously decelerating segment after the mouth.
#include "../late-1042/search/motion.h"
struct Trace {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int w,float,float,float){
        if(prev && q && r==50 && (w==1034||w==1038))pair=true;
        prev=q && r==50 && w==903;
    }
};
struct Best {
    double score=-1e10;
    int hits=0;
    string row;
};
map<string,Best> records;
int main(int argc,char **argv){
    init();
    long n=0,passed=0,pairs=0;
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream input(file);
        assert(input.good());
        string row,name;
        int line=0;
        while(getline(input,row)){
            ++line; ++n;
            istringstream s(row);
            int id,j,x,y,u,v,k=0;
            M m{};
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
            }else if(file.find("/triple")!=string::npos||file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }else if(file.find("fast-join")!=string::npos){
                s>>id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s);
            bool fail=false;
            for(int t=0;t<12&&m.z>4067;t++)if(frame(m)<0){fail=true;break;}
            if(fail||m.x<-6869||m.x>-5845||m.y<=-4600||m.z>4067||m.z<3600)continue;
            ++passed;
            const M gate=m;
            vector<int> route;
            for(int t=2;t<=116&&abs(m.s)>=255;t++){
                Trace obs;
                int w=frame(m,obs);
                if(obs.pair)++pairs;
                if(w<0)break;
                if(!w)continue;
                route.push_back(w);
                if(w!=1190&&w!=1189)continue;
                int a=s16(m.a+(m.s<0?32768:0));
                int da=abs(int(s16(a+12784)));
                double d=hypot(m.x-1826.552490234375,m.z+5925.45947265625);
                auto take=[&](string key,double score){
                    auto &b=records[to_string(w)+key];
                    ++b.hits;
                    if(score<=b.score)return;
                    b.score=score;
                    ostringstream out;
                    out<<setprecision(10)<<file<<" "<<line<<" "<<t<<" "<<gate.x<<" "<<gate.z<<" "<<gate.s<<" "<<gate.a
                       <<" | "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<d<<" "<<da<<" |";
                    for(int r:route)out<<" "<<r;
                    b.row=out.str();
                };
                take("any",-t+abs(m.s)/500.);
                if(!(sn(a)<0))continue;
                string key=m.s>0?"positive":"negative";
                take(key+"Fast",abs(m.s));
                take(key+"Early",-t+abs(m.s)/500.);
                if(m.s<0)continue;
                if(a>=-16384){
                    take("quadrantFast",m.s);
                    take("quadrantEarly",-t+m.s/500.);
                }
                take("dist",-d);
                if(t<74){
                    take("before74dist",-d);
                    if(d<=100)take("before74angle",-da);
                }
                if(d<=100){
                    take("nearFast",m.s);
                    take("nearEarly",-t+m.s/500.);
                    if(da<=1024){
                        take("alignedFast",m.s);
                        take("alignedEarly",-t+m.s/500.);
                    }
                }
                if(d<=300)take("within300",m.s);
                if(da<=1024)take("angleFast",m.s);
            }
        }
    }
    cout<<"rows "<<n<<" gates "<<passed<<" pairs "<<pairs<<endl;
    for(auto &[key,b]:records)cout<<key<<" "<<b.hits<<" "<<b.row<<"\n";
}
