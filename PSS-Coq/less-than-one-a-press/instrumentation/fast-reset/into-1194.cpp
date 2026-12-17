// Controller-route summary, checking the sequence from 1194 to 1189.
#include "../late-1042/search/motion.h"

struct Observe {
    int last=0,pair=0,hit=0;
    void step(int,float,float,float,int,float,float){last=0;}
    void touch(int q,float r,int w,float,float,float){
        if(q&&r==50&&last==903&&(w==1034||w==1038))pair=w;
        if(q&&r==50&&w==1194)hit=w;
        last=q&&r==50?w:0;
    }
};

struct Best{
    long count=0;
    double score=-1e10;
    string row;
};

map<string,Best> stats;
map<tuple<int,int,int>,int> runs;
set<tuple<float,float,float,float,int,int>> seen;
struct Counts {long n=0,hit=0,first=0,two=0,three=0,positive=0,fast=0,pairs=0;};
Counts total;

void inspect(string file,int id,M m,int start){
    bool hit=false,first=false,two=false,three=false,positive=false,fast=false;
    total.n++;
    seen.insert({m.x,m.y,m.z,m.s,m.a,m.f});
    int prior=0,last=0;
    vector<int> route;
    M before94{}, turn94{},turn38{};
    for(int k=start+1;k<=3795 && fabs(m.s)>240;k++){
        M before=m;
        Observe ev;
        int w=frame(m,ev);
        if(ev.hit)hit=true;
        if(ev.pair) {
            total.pairs++;
            cout<<"pair "<<file<<" "<<id<<" "<<k<<" "<<ev.pair<<"\n";
        }
        if(w<0)break;
        auto take=[&](string name,double s){
            auto& record=stats[name];
            ++record.count;
            if(s<=record.score)return;
            record.score=s;
            ostringstream line;
            line<<setprecision(10)<<file<<" "<<id<<" "<<k<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f;
            for(int r:route)line<<" "<<r;
            if(w==1189 && prior==1194 && last==1038)
                for(auto state:{before94,turn94,turn38})line<<" | "<<state.x<<" "<<state.z<<" "<<state.s<<" "<<state.a;
            record.row=line.str();
        };
        if(m.s<=-310 && m.x>=-2210 && m.x<=-810 && m.z>=-5324 && m.z<=-3324){
            double dist=hypot(m.x+1510.151,m.z+4324.123);
            take("closestPoint",-dist);
            take("closestYaw",-abs(int(s16(m.a+6858))));
            take("pointYaw",-hypot(dist,(m.a+6858)*.32));
        }
        if(w==0)continue;
        route.push_back(w);
        double gap=hypot(m.x-1889.306641,m.z+5819.151855);
        int a=s16(m.a+(m.s<0?32768:0));
        int da=abs(int(s16(a+14033)));
        if(w==1194){
            first=true;before94=before;turn94=m;
            take("turn94",abs(m.s));
            if(m.s>0){
                take("positive94",m.s);
                take("entryYaw",-abs(int(s16(before.a+6858))));
            }
        }
        if(last==1194&&w==1038){
            two=true;turn38=m;
            take("turn38",abs(m.s));
            if(m.s<0)take("negative38",-m.s);
        }
        if(prior==1194&&last==1038){
            runs[{w,m.s>0,route.size()>3?route[route.size()-4]:0}]++;
            if(w==1189){
                three=true;
                take("turn89",abs(m.s));
                take("turn89gap",-gap);
                take("turn89angle",-da);
                if(m.s>0){
                    positive=true;
                    if(m.s>=312.692230f)fast=true;
                    take("positive89",m.s);
                    take("positive89gap",-gap);
                    take("positive89angle",-da);
                }
            }
        }
        if(w==1189 && m.s>0 && a<0 && a>-16384){
            take("all89",m.s);
            take("all89gap",-gap);
            take("all89angle",-da);
            if(last==1038)take("all3889",m.s);
        }
        if(w==1189&&last==1038&&abs(m.s)>=306)take("fast3889",-da);
        prior=last;
        last=w;
    }
    total.hit+=hit; total.first+=first; total.two+=two; total.three+=three;
    total.positive+=positive; total.fast+=fast;
}

void report(string label){
    auto &t=total;
    cout<<label<<" "<<t.n<<" "<<t.hit<<" "<<t.first<<" "<<t.two<<" "<<t.three<<" "<<t.positive<<" "<<t.fast<<" "<<t.pairs<<" "<<seen.size()<<"\n";
}
int main(int argc,char** argv){
    init();
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream input(file);
        assert(input.good());
        string row,name;
        int n=0;
        while(getline(input,row)){
            istringstream s(row);
            int id,j,x,y,u,v,k;
            M m{};
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
                k=3611;
            }else if(file.find("/triple")!=string::npos||file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                k=3613;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s&&(m.s==0||abs(m.s)>300));
            inspect(file,++n,m,k);
        }
        report(file);
    }
    for(auto &[key,count]:runs){
        auto [w,pos,prev]=key;
        cout<<"turns "<<prev<<" 1194 1038 "<<w<<" "<<pos<<" "<<count<<endl;
    }
    for(auto &[name,b]:stats)cout<<setprecision(10)<<name<<" "<<b.count<<" "<<b.score<<" "<<b.row<<endl;
}
