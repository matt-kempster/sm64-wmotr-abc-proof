// Continuous first-person deceleration from JP starts, before and after 997.
#include "../late-1042/search/motion.h"
struct Watch{
    bool hit=false,pair=false;
    int prev=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(q&&r==50&&prev==903&&(w==1034||w==1038))pair=true;
        if(w==997)hit=true;
        prev=q&&r==50?w:0;
    }
};
struct Record {
    double score=1e20;
    long hits=0;
    string row;
};
const double speed=340.7767333984375;
struct Target{float x,z;int h;};
constexpr Target goals[]={{-1877.625,-3569,8472},{-1910.875,-3549.875,8503}};
map<string,Record> best;
map<string,long> counts;
void test(string file,int line,M m,string tag){
    for(int q=0;q<12&&m.z>4067;++q)if(frame(m)<0)return;
    if(m.z>4067||m.z<3600||m.x< -6869||m.x> -5845||m.y<=-4600)return;
    if(tag=="normal")tag=m.a?"walk":"reset";
    counts[tag]++;
    vector<int> route;
    for(int t=2;t<=84&&abs(m.s)>275;t++){
        M b=m;
        Watch obs;
        int wall=frame(m,obs);
        if(obs.pair)counts[tag+"Pair"]++;
        if(wall<0)break;
        if(wall)route.push_back(wall);
        if(wall&&route.size()>1 && route[route.size()-2]==1136&&b.s>0&&14354<=b.a&&b.a<=14418)
            ++counts[tag+"next1136_"+to_string(wall)];
        if((wall==1009 && b.s>0)||((wall==1135||wall==1136) && b.s<0)){
            int lo=wall==1009?14354:1096;
            double d=hypot(b.x+1779.5,b.z+3482.75);
            int err=max({lo-b.a,b.a-lo-64,0});
            auto record=[&](string label,double score){
                auto &r=best[tag+"wall"+to_string(wall)+label];
                r.hits++;
                if(score>=r.score)return;
                r.score=score;
                ostringstream out;out<<setprecision(10)<<file<<" "<<line<<" "<<t-1<<" "<<b.x<<" "<<b.y<<" "<<b.z<<" "<<b.s<<" "<<b.a<<" "<<d<<" "<<err<<" |";
                for(int w:route)out<<" "<<w;
                r.row=out.str();
            };
            record("speed",-abs(b.s));
            record("angle",err);
            if(!err)record("aligned",wall==1009?d:-abs(b.s));
            if(wall==1009){
                record("distance",d);
                if(b.s>=340.776733f)record("fast",d);
                if(route.size()>=2&&route[route.size()-2]==1135)record("via1135",err);
            }
        }
        if(b.s<=0)continue;
        if(wall!=997&&wall!=1001&&!obs.hit&&(b.x<-3170||b.x>-730||b.z>-2100||b.z<-4850))continue;
        bool turn=wall==997;
        if(turn)counts[tag+"997"]++;
        if(wall==1001)counts[tag+"1001"]++;
        if(obs.hit)counts[tag+"Touch"]++;
        if(obs.hit&&b.s>=speed)counts[tag+"TouchFast"]++;
        for(int j=0;j<2;++j){
            auto g=goals[j];
            int da=abs(int(s16(b.a-g.h)));
            double d=hypot(b.x-g.x,b.z-g.z);
            double dv=hypot(b.s*sn(b.a)-speed*sn(g.h),b.s*cs(b.a)-speed*cs(g.h));
            auto take=[&](string key,double score){
                auto &r=best[tag+key+to_string(j)];
                ++r.hits;
                if(score>=r.score)return;
                r.score=score;
                ostringstream out;
                out<<setprecision(11)<<file<<" "<<line<<" "<<t-1<<" "<<b.x<<" "<<b.y<<" "<<b.z<<" "<<b.s<<" "<<b.a<<" "<<b.f<<" "<<d<<" "<<da<<" "<<dv<<" | "<<wall<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" |";
                for(int a:route)out<<" "<<a;
                r.row=out.str();
            };
            if(b.s>=speed){take("fast",d);take("fastJoint",hypot(d,dv));}
            if(b.s==speed)take("exact",d);
            if(da<=100)take("aim",d);
            if(d<100)take("near",-b.s);
            if(d<20)take("pos",-b.s);
            if(obs.hit)take("hit",-b.s);
            if(wall==1001)take("partner",-b.s);
            if(!turn)continue;
            if(j==0&&8408<=b.a&&b.a<=8516)counts[tag+"Range"]++;
            if(j==0&&route.size()>1){
                string prev=to_string(route[route.size()-2]);
                take("nearest"+prev,max({0,8408-b.a,b.a-8516}));
            }
            take("best",-b.s);
            take("distance",d);
            take("angle",da);
            take("joint",hypot(d,dv));
            if(d<100)take("close",-b.s);
            if(da<=500)take("facing",-b.s);
            if(j==0)take("departure",hypot(m.x+1635.765,m.z+3339.457));
            if(da<=500&&d<=100)take("both",-b.s);
            if(j==0&&route.size()>1)counts[tag+"prev"+to_string(route[route.size()-2])]++;
        }
    }
}
// A relaxed geometric comparison. Neither grid certifies controller entry.
void gridTest(bool straight){
    long long rows=0,gates=0,touch=0,turn=0,fast=0,good=0;
    double closest=1e9;
    M gate{},before{},after{};
    int at=0;
    for(int i=0;i<(straight?225:1049);++i)
    for(int j=0;j<(straight?4921:57);++j)
    for(int k=0;k<(straight?1:6);++k){
        ++rows;
        M g=straight?M{-6970.f+.25f*j,-4587,6475,-383.7767333984375f+i/32.f,0,1795}:
                     M{-6868.f+18*j,-4500,3712.f+64*k,-376.7767333984375f,-8384+16*i,0};
        if(!straight){
            g.f=floorAt(g.x,g.y,g.z,g.y);
            if(!g.f||g.y< -4600 || g.y> -4200)continue;
        }
        int polls=0;
        bool skip=false;
        while(g.z>4067 && polls++<12)if(frame(g)<0){skip=true;break;}
        if(skip||g.z>4067||g.z<3600||g.x< -6869||g.x> -5845||g.y<=-4600)continue;
        ++gates;
        M m=g;
        for(int t=2;t<=75&&fabs(m.s)>=300;++t){
            Watch q;
            M b=m;
            int w=frame(m,q);
            if(w<0)break;
            if(b.s<=0)continue;
            if(q.hit)touch++;
            if(w!=997)continue;
            turn++;
            if(b.s>=speed){
                fast++;
                double d=hypot(b.x-goals[0].x,b.z-goals[0].z);
                if(d<closest){closest=d;gate=g;before=b;after=m;at=t;}
            }
            if(b.a>=8408&&b.a<=8516)good++;
        }
    }
    cout<<"grid "<<straight<<" "<<rows<<" "<<gates<<" "<<touch<<" "<<turn<<" "<<fast<<" "<<good<<"\n";
    if(at){cout<<"gate";gate.print();cout<<" before "<<at-1;before.print();cout<<" turn";after.print();cout<<endl;}
}
// If the specified preceding reflections hold, the arriving heading at
// 997 is C minus the mouth heading. Sample both preparatory yaws and
// representatives throughout the wider interval, retaining actual turns.
void lanes(){
    for(int c:{614,3412,6614,7184}){
        long n=0,turns=0,hit=0;
        int lo=65536,hi=-65536,nearest=65536;
        for(int a:{8408,8424,8440,8456,8472,8488,8503,8516}){
            for(int i=0;i<17;i++)
            for(int j=0;j<=50;++j)
            for(int k=0;k<45;++k){
                M m{-6865.f+8*j,-4500,3712.f+8*k,
                    i==16?-376.7767333984375f:-361.88385009765625f+.8f*i,c-a,0};
                m.f=floorAt(m.x,m.y,m.z,m.y);
                if(!m.f||m.y<-4600||m.y>-4300)continue;
                ++n;
                for(int t=2;t<=75&&fabs(m.s)>=275;++t){
                    M b=m;
                    int w=frame(m);
                    if(w<0)break;
                    if(w!=997||b.s<=0)continue;
                    ++turns;
                    lo=min(lo,b.a);hi=max(hi,b.a);
                    nearest=min(nearest,max({0,8408-b.a,b.a-8516}));
                    if(8408<=b.a&&b.a<=8516)++hit;
                }
            }
        }
        cout<<"lane "<<c<<" "<<n<<" "<<turns<<" "<<hit<<" "<<lo<<" "<<hi<<" "<<nearest<<endl;
    }
}
int main(int argc,char **argv){
    init();
    if(argc==1){gridTest(true);gridTest(false);return 0;}
    if(string(argv[1])=="lanes"){lanes();return 0;}
    for(int id:{997,1001,1129,1135,1136,1139,1140,1156,1209,1054})cout<<id<<" "<<ts[id].ang<<"\n";
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream in(file);assert(in);
        string row;
        int line=0;
        bool kick=file.find("fork-kick")!=string::npos||file.find("positive-join")!=string::npos||file.find("lip-")!=string::npos;
        bool reset=file.find("fast1205")!=string::npos||file.find("fast-join")!=string::npos||file.find("bend-inputs")!=string::npos;
        while(getline(in,row)){
            ++line;
            istringstream s(row);
            M m{};
            string name;
            int id,a,b,c,d,e,n;
            s>>id;
            if(!reset){
                if(file.find("lip-walk")!=string::npos)s>>a>>b>>c>>d>>n;
                else s>>name>>a>>b>>c>>d>>e>>n;
            }
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s);
            test(file,line,m,kick?"kick":"normal");
        }
    }
    for(auto &[label,n]:counts)cout<<label<<" "<<n<<"\n";
    for(auto &[label,r]:best)cout<<label<<" "<<r.hits<<" "<<r.row<<"\n";
}
