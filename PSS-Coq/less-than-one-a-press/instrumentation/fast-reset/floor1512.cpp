// Search a different approach to 1191 that lets the road supply the next turn.
// Only redirect() supplies a subsequent yaw, on an independent copy of
// a floor 1508 arrival. See steering-window.md for the JP checks.
#include "../late-1042/search/motion.h"

void cross(bool fixed) {
    int starts=0, turns=0, direct=0, seen=0, changed=0, good=0, airborne=0;
    map<int,int> next, air;
    int first=99, delayed=99;
    M b0{},b1{},b2{};
    int best=32769, n0=0;
    for(int x=600;x<=1700;x+=fixed?4:20)
    for(int z=-6900;z<=-5600;z+=fixed?4:20) {
        M b{float(x),0,float(z),320.780700684f,0,0};
        b.f=floorAt(x,-2100,z,b.y);
        if(b.f<1450 || b.f>1550)continue;
        for(int a=fixed?19774:-32768;a<32768;a+=fixed?65536:64) {
            b.a=a;
            ++starts;
            M m=b;
            int w=frame(m);
            if(w!=1191 && w!=1192)continue;
            ++turns;
            int t=0;
            bool hit=false;
            M p{};
            for(int n=1;n<=12;++n) {
                w=frame(m);
                if(w<0) {
                    if(t && w==-1) {
                        ++airborne;
                        if(!air[m.f]++ || n<first || n-t<delayed){
                            printf("air %d after %d",n,t);b.print();p.print();m.print();puts("");
                        }
                        first=min(first,n); delayed=min(delayed,n-t);
                    }
                    break;
                }
                if(w)hit=true;
                if(!t && n<=5 && m.f==1512) {
                    t=n; p=m; ++seen;
                    if(!hit) ++direct;
                }
                if(!t && n>=5)break;
                if(t && w && n>t) {
                    ++next[w];
                    if(n==t+1)++changed;
                    int dist=abs(int(s16(m.a+7408+(m.s>0?32768:0))));
                    if(dist<best) {
                        best=dist; b0=b; b1=p; b2=m; n0=n;
                    }
                    if(dist<=14)++good;
                    break;
                }
            }
        }
    }
    printf("fixed %d starts %d turns %d seen %d direct %d immediate %d air %d near %d walls",
           fixed,starts,turns,seen,direct,changed,airborne,good);
    for(auto [i,k]:next) printf(" %d:%d",i,k);
    for(auto [i,k]:air) printf(" air%d:%d",i,k);
    puts("");
    if(best<32769){
        printf("best %d at %d",best,n0); b0.print(); b1.print(); b2.print(); puts("");
    }
}

// Optional input tables in the same formats as to997.cpp. A controller
// origin for a start does not establish the modeled continuation in JP.
int readRows=0, crossings=0, falls=0, immediate=0;
map<int,int> byWall, firstAir;
float maxCross=0, maxAir=0;
int delay=100;
// Compare positive-speed entries just before the wall, and negative
// arrivals on 1508 two updates after. Rank horizontal distances separately.
struct Nearest {
    int count=0, row=0;
    string table;
    double error=1e9;
    M point{};
    void add(double d, string file, int line, M m) {
        ++count;
        if(d<error){row=line;table=file;point=m;error=d;}
    }
    void report(const char *name) {
        printf("%s count %d distance %.6f %s %d",name,count,error,table.c_str(),row);
        point.print();puts("");
    }
};
Nearest incoming, road, aligned, exits;
int pairs=0, drops=0;

struct Pair {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float) {
        if(q && r==50 && prev && (id==1034 || id==1038)) pair=true;
        prev=q && r==50 && id==903;
    }
};

void redirect(M m, const string &file, int line) {
    for(int yaw=-7408;yaw<=-7394;++yaw) {
        M p=m;
        p.a=yaw;
        for(int n=1;n<=10;++n){
            Pair obs;
            int w=frame(p,obs);
            if(n==1 && (w==1189 || w==1190))
                exits.add(hypot(p.x-1899.43042,p.z+5802.00293),file,line,p);
            if(obs.pair){
                ++pairs;
                drops+=w==-1 && p.s>0 && p.x>=919;
                break;
            }
            if(w<0)break;
        }
    }
}

void test(string file, int line, M m) {
    ++readRows;
    int departure=-100, cut=0, turn=0;
    M p{};
    for(int t=1;t<=115 && abs(m.s)>240;++t) {
        M prev=m;
        int w=frame(m);
        if(w<0) {
            if(w==-1 && cut) {
                ++falls;
                ++firstAir[t-cut];
                if(t-cut<delay || abs(m.s)>maxAir) {
                    delay=min(delay,t-cut);
                    maxAir=max(maxAir,abs(m.s));
                    printf("fall %s %d timing %d %d %d",file.c_str(),line,departure,cut,t);
                    p.print();m.print();puts("");
                }
            }
            return;
        }
        if(cut && w) {
            if(t==cut+1)++immediate;
            return;
        }
        if(w==1191 || w==1192) {
            departure=t;
            turn=w;
            if(prev.s>0) {
                double d=hypot(prev.x-1385.,prev.z+6109.);
                incoming.add(d,file,line,prev);
                if(abs(prev.a-19774)<=512)aligned.add(d,file,line,prev);
            }
        }
        if(t==departure+2 && m.s<0 && m.f==1508) {
            road.add(hypot(m.x-1707.61865234375,m.z+5572.38427734375),file,line,m);
            redirect(m,file,line);
        }
        if(!cut && m.f==1512 && t>departure && t<=departure+8) {
            ++crossings;
            ++byWall[turn];
            p=m;
            cut=t;
            if(abs(m.s)>maxCross) {
                maxCross=abs(m.s);
                printf("fast %s %d timing %d %d",file.c_str(),line,departure,cut);
                p.print();puts("");
            }
        }
    }
}

int main(int argc,char **argv) {
    init();
    if(argc==1) {cross(true);cross(false);return 0;}
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream in(file);assert(in);
        string row;
        int line=0;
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
            test(file,line,m);
        }
    }
    incoming.report("incoming");
    aligned.report("within512");
    road.report("road");
    exits.report("redirect");
    printf("supplied on 1508 pairs %d drops %d\n",pairs,drops);
    for(auto [w,k]:byWall)printf("turn %d count %d\n",w,k);
    for(auto [dt,k]:firstAir)printf("air delay %d count %d\n",dt,k);
    printf("total %d crosses %d immediate %d falls %d\n",readRows,crossings,immediate,falls);
}
