// JP ground model. Investigate approaching the first fast 770 turn via 779.
#include "../late-1042/search/motion.h"
constexpr int target[] = {770,779,770,1130,1139,997,1198,1191};
struct Check {
    int n=0,last=0,extra=0;
    M first{},end{};
    void trace(M p, int steps=80, bool print=false) {
        for(int t=1;t<=steps;t++){
            int w=frame(p);
            if (print && (t<=9||w)) { printf(" t=%d w=%d",t,w);p.print();puts("");}
            if (w<0)break;
            if (!w)continue;
            if (w!=target[n])break;
            if (!n)first=p;
            else if(n<3)extra+=t-last-5;
            last=t;
            end=p;
            if(++n==8)break;
        }
    }
};
struct Stats {
    int total=0,seen770=0,best=0,first=0,fast=0,full=0,fastfull=0;
    float near=1e9f;
    string id{};
    M from{},contact{};
    void add(string src,M p){
        ++total;
        Check c;
        c.trace(p);
        if(!c.n)return;
        ++seen770;
        best=max(best,c.n);
        first+=c.n>=2;
        fast+=c.n>=3&&c.extra<=0;
        full+=c.n==8;
        fastfull+=c.n==8&&c.extra<=0;
        float gap=hypot(c.first.z-2049, .15f*float(s16(c.first.a-(c.first.s<0?5841:-26927))));
        if(gap<near){id=src;from=p;contact=c.first;near=gap;}
    }
    void show(const string &label){
        printf("%s total %d 770 %d best %d return %d fast %d full %d fastfull %d\n",label.c_str(),total,seen770,best,first,fast,full,fastfull);
        if(seen770){
            printf(" nearest %s before",id.c_str());from.print();printf(" after");contact.print();puts("");
            Check c;c.trace(from,80,true);
        }
    }
};
map<string,Stats> stats;
long total;
void timed(const string &file,int line,M p){
    total++;
    for(int i=0;i<30 && fabs(p.s)>=330 && p.z>2350;i++){
        int w=frame(p);
        if (w<0)break;
        if(w==779||w==773||w==780||w==781){
            stats[to_string(w)+(p.s<0?"-":"+")].add(file+" "+to_string(line)+" t+"+to_string(i+1),p);
            break;
        }
        if(w==770)break;
    }
}
void tables(int argc,char **argv) {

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
            int id,a,b,cam,d,e,n;
            if(file.find("side1198")==string::npos){
                s>>id;
                if(!reset){
                    if(file.find("lip-walk")!=string::npos)s>>a>>b>>cam>>d>>n;
                    else s>>name>>a>>b>>cam>>d>>e>>n;
                }
            }
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s);
            timed(file,line,m);
        }
    }

}


int main(int argc,char**argv){
    init();
    // Keep the JP row 2415 pre-deceleration position and speed and supply
    // every possible heading. Compare the turn order and crossing times.
    Stats east;
    int incoming=0,best=0;
    for(int a=-32768;a<=32767;++a){
        M p{-5812.7919921875f,-4587,4172.9423828125f,-355.1838073730469f,a,1784};
        for(int i=0;i<20;i++){
            int w=frame(p);
            if(w==779){
                east.add(to_string(a),p);
                Check c;c.trace(p);
                if(c.n>best){
                    best=c.n;
                    printf("longest %d yaw %d before",best,a);
                    p.print();puts("");
                }
                ++incoming;
            }
            if(w)break;
        }
    }
    printf("supplied east 779 first %d\n",incoming);
    east.show("supplied east");
    for(int sign:{-1,1}){
        Stats s;
        for(int z=3400;z<=3700;++z)for(int a=-5855;a<=-5841;a++){
            M p{-6819,0,float(z),sign*361.783843994140625f,sign==-1?a:s16(a+32768),0};
            p.f=floorAt(p.x,-4100,p.z,p.y);
            s.add("grid",p);
        }
        s.show("supplied "+to_string(sign));
    }
    tables(argc,argv);
    printf("read %ld\n",total);
    for(auto &[label,s]:stats)s.show("controller "+label);
}
