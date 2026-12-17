// Compare earlier controller lines to four prepared points before 1041.
#include "../late-1042/search/motion.h"
struct Trace {
    int prev=0;
    bool bend=false;
    bool pair=false;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(prev==903 && q && r==50 && (w==1034||w==1038))pair=true;
        prev=q&&r==50?w:0;
        if(w==1201 || w==1026)bend=true;
    }
};
struct Best {
    double score=-1e10;
    int hits=0;
    string row;
};
map<string,Best> records;
const double X[]={1620,1490,1450,1410},Z[]={-5054.004883,-5024.179688,-5014.978516,-5005.726074};
int main(int argc,char **argv){
    init();
    map<string,int> counts;
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream input(file);
        assert(input.good());
        string row,name;
        int line=0;
        bool kick=file.find("fork-kick")!=string::npos || file.find("positive-join")!=string::npos || file.find("lip-")!=string::npos;
        while(getline(input,row)){
            ++line;
            istringstream s(row);
            int id,j,x,y,u,v,k;
            M m{};
            if(file.find("lip-walk")!=string::npos)
                s>>id>>j>>x>>y>>u>>k;
            else
                s>>id>>name>>j>>x>>y>>u>>v>>k;
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s);
            bool fail=false;
            for(int t=0;t<12&&m.z>4067;t++)if(frame(m)<0){fail=true;break;}
            if(fail||m.x<-6869||m.x>-5845||m.y<=-4600||m.z>4067||m.z<3600)continue;
            string key=kick?"kick":"angle";
            if(!kick&&!m.a)continue;
            ++counts[key];
            vector<int> route;
            bool bend=false,bounce=false,turned=false;
            for(int t=2;t<=110&&abs(m.s)>=255;t++){
                Trace obs;
                int w=frame(m,obs);
                if(obs.pair)counts["pairs"]++;
                if(w<0)break;
                if(w)route.push_back(w);
                if(obs.bend&&!bend){++counts[key+"Bend"];bend=true;}
                if(w==1184)bounce=true;
                if(w==1201||w==1026)turned=true;
                if(m.x<-2000||m.z>-2200)continue;
                double d=1e6;
                for(int p=0;p<4;++p)d=min(d,hypot(m.x-X[p],m.z-Z[p]));
                int da=abs(int(s16(m.a+20407)));
                auto take=[&](string label,double score){
                    auto &b=records[key+label];
                    ++b.hits;
                    if(score<=b.score)return;
                    b.score=score;
                    ostringstream out;
                    out<<setprecision(10)<<file<<" "<<line<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<d<<" "<<da<<" "<<bend<<" "<<bounce<<" |";
                    for(int r:route)out<<" "<<r;
                    b.row=out.str();
                };
                if((w==1041||w==1045)&&m.s<0){
                    take("turn",abs(m.s));
                    take(to_string(w),abs(m.s));
                    if(turned)take("fromTurn"+to_string(w),abs(m.s));
                    if(!bounce)take("skip",abs(m.s));
                    if(bend)take("viaBend",abs(m.s));
                }
                if(w==1026||w==1201||w==1184)take(to_string(w),abs(m.s));
                if(m.s<=0)continue;
                bool sw=sn(m.a)<0&&cs(m.a)<0;
                if(m.s>=316.69781494){
                    take("fast",-d);
                    if(sw)take("fastSW",-d);
                    if(!bounce)take("fastSkip",-d);
                    if(bend)take("fastBend",-d);
                }
                if(m.x<0)continue;
                if(turned&&sw)take("swAfterTurn",-d);
                if(m.f==1512||m.f==1514){
                    take("floor",m.s);
                    if(sw)take("floorSW",m.s);
                    if(turned)take("fromTurnFloor",m.s);
                }
                if(d<500){
                    if(turned)take("fromTurnNear",m.s);
                    if(turned&&sw)take("fromTurnNearSW",m.s);
                    take("near",m.s);
                    if(sw)take("nearSW",m.s);
                    if(bend)take("bend",m.s);
                    if(sw&&bend)take("bendSW",m.s);
                    if(sw&&!bounce)take("skipSW",m.s);
                }
            }
        }
    }
    for(auto &[name,n]:counts)cout<<name<<" "<<n<<"\n";
    for(auto &[name,b]:records)cout<<name<<" "<<b.hits<<" "<<b.row<<"\n";
}
