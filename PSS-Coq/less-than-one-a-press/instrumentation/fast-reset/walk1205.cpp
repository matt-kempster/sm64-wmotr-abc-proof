// Compare JP walking and jump kick starts to the earlier 1205 preparation.
#include "../late-1042/search/motion.h"
struct Trace {
    int prev=0;
    bool bend=false;
    bool pair=false;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(prev==903 && q && r==50 && (w==1034||w==1038))pair=true;
        prev=q&&r==50?w:0;
        if(w==1205 || w==1195)bend=true;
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
    for(int id:{997,1008,1009,1007,1205,1195,1014,1201,1202,1135,1139,1140})cout<<"wall "<<id<<" "<<ts[id].ang<<"\n";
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
            if(!kick&&!m.a)key="straight";
            ++counts[key];
            vector<int> route;
            int last=0,prior=0,turn=0,gap=0;
            float speed1205=0;
            for(int t=2;t<=90&&abs(m.s)>=280;t++){
                Trace obs;
                int w=frame(m,obs);
                if(obs.pair)counts["pairs"]++;
                if(w<0)break;
                if(w)route.push_back(w);
                double d=hypot(m.x+1720,m.z+3962.75);
                int da=abs(int(s16(m.a-1920)));
                double p=hypot(m.x+1772,m.z+4281);
                int dh=abs(int(s16(m.a-17648)));
                auto take=[&](string label,double score){
                    auto &b=records[key+label];
                    ++b.hits;
                    if(score<=b.score)return;
                    b.score=score;
                    ostringstream out;
                    out<<setprecision(10)<<file<<" "<<line<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<d<<" "<<da<<" "<<p<<" "<<dh<<" |";
                    for(int r:route)out<<" "<<r;
                    b.row=out.str();
                };
                if(m.s<0){
                    if(m.s<=-337.7767333984375)take("fast",-d);
                    if(d<=200)take("near",abs(m.s));
                    if(d<=100)take("aim",-da);
                    if(da<=500)take("aligned",-d);
                    take("close",-d);
                    if(w==1008)take("1008",-da);
                    if(w==1008)take("1008speed",abs(m.s));
                    if(last==1008&&!w)take("after1008",-d);
                    if(w==1014&&(last==1205||last==1195)){
                        take("transfer",abs(m.s));
                        take("transferAim",-abs(int(s16(m.a-7334))));
                        if(prior==1008)take("full",abs(m.s));
                        if(t-turn==3)take("three",-abs(int(s16(m.a-7334))));
                    }
                }
                if(obs.bend)take("contact",abs(m.s));
                if((w==1205||w==1195)&&m.s>0){
                    speed1205=m.s;
                    take("turn",m.s);
                    take("heading",-dh);
                    take("pos",-p);
                    if(last==1008)take("via",m.s);
                    if(last==1009)take("via1009",m.s);
                    if(last==997)take("via997",m.s);
                }
                if(m.s>0&&p<=200)take("toward",-dh);
                if(w && route.size()>=4 && last==1014 && prior==1205 && route[route.size()-4]==1009 && m.s>0){
                    take("after1014_"+to_string(w),m.s);
                    take("after1014Yaw",-abs(int(s16(m.a-20516))));
                    if(speed1205>=316.88385009765625f)take("fast1014Yaw",-abs(int(s16(m.a-20516))));
                }
                if(w==1201&&last==1014&&(prior==1205||prior==1195)){
                    take("sequence",-abs(int(s16(m.a-20516))));
                    take("sequenceSpeed",m.s);
                    if(gap==3 && t-turn==4)take("onTime",m.s);
                }
                if(w){prior=last;last=w;gap=t-turn;turn=t;}
            }
        }
    }
    for(auto &[name,n]:counts)cout<<name<<" "<<n<<"\n";
    for(auto &[name,b]:records)cout<<name<<" "<<b.hits<<" "<<b.row<<"\n";
}
