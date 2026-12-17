// Supplied flat endpoints just before first-person deceleration.
// See lip-grid.md. Supports are read from the same local JP surface dump.
#include "../late-1042/search/motion.h"

struct Seen {
    bool prev=false; int pair=0;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int w,float,float,float){
        if(prev && q && r==50 && (w==1034 || w==1038))pair=w;
        prev=q && r==50 && w==903;
    }
};
struct Record {
    int n=0, k=0;
    double score=-1e8;
    M start{}, result{};
};
struct Report {
    map<string,Record> best;
    int trials=0;
    void note(string label,double score,M start,M m,int k){
        auto &r=best[label];
        ++r.n;
        if(r.score<score)r={r.n,k,score,start,m};
    }
};
void inspect(M start, Report &report, bool trace=false){
    M m=start;
    bool mouth=false;
    ++report.trials;
    for(int k=1;k<=85 && abs(m.s)>=270;k++){
        Seen seen;
        int w=frame(m,seen);
        if(trace && (w||k<5)){
            printf("%d wall %d",k,w);
            m.print();puts("");
        }
        if(seen.pair)report.note("pair",abs(m.s),start,m,k);
        if(w<0)break;
        if(!mouth && m.z<=4067){
            mouth=true;
            report.note("mouth",abs(m.s),start,m,k);
        }
        if(w==1044 && m.s<0)report.note("1044-",abs(m.s),start,m,k);
        if(w==1186 && m.s>0)report.note("1186+",m.s,start,m,k);
        if(w==1041 && m.s<0)report.note("1041-",abs(m.s),start,m,k);
        if(w==1194 && m.s>0)report.note("1194+",m.s,start,m,k);
        if(w==1038 && m.s<0)report.note("1038-",abs(m.s),start,m,k);
        if((w!=1189 && w!=1190) || m.s<=0)continue;
        double d=hypot(m.x-1889.306641,m.z+5819.151855);
        double e=abs(int(s16(m.a+14033)));
        report.note(to_string(w)+"+",m.s,start,m,k);
        report.note("near",-d,start,m,k);
        if(d<=1)report.note("near-yaw",-e,start,m,k);
        if(d<=100)report.note("within100-yaw",-e,start,m,k);
        if(e==0)report.note("exact-yaw",-d,start,m,k);
        if(e<=16)report.note("yaw16",-d,start,m,k);
        if(m.a==-10591)report.note("intermediate",-d,start,m,k);
    }
}
int main(int argc,char **argv){
    init();
    if(argc==5){
        M m{stof(argv[1]),-4587,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        Report r;
        inspect(m,r,true);
        return 0;
    }
    if(argc==2 && string(argv[1])=="--speed"){
        map<int,Report> rows;
        #pragma omp parallel for schedule(dynamic,1)
        for(int speed=345*4;speed<=384*4;speed++){
            Report r;
            for(int z=4068;z<=4215;z+=14)
                for(int x=-6878;x<=-6800;x+=6)
                    for(int yaw:{-1728,-1637}){
                        M m{float(x),-4587,float(z),-speed/4.f,yaw,0};
                        m.f=floorAt(m.x,m.y,m.z,m.y);
                        if(m.f && fabs(m.y+4587)<=0.1f)inspect(m,r);
                    }
            #pragma omp critical
            {rows.emplace(speed,r);}
        }
        for(auto &[speed,r]:rows){
            for(auto &[label,res]:r.best){
                printf("%d %d %s %d %.6f",speed,r.trials,label.c_str(),res.n,res.score);
                res.start.print();printf(" -> %d",res.k); res.result.print();puts("");
            }
        }
        return 0;
    }
    float s=argc>=2?stof(argv[1]):-355.721466f;
    Report rows[2];
    #pragma omp parallel for schedule(dynamic,1)
    for(int side=0;side<2;side++){
        for(int z=4068;z<=4215;z+=7)
            for(int x=-6878;x<=-6800;x+=3)
                for(int yaw=-4608;yaw<=512;yaw+=16){
                    M m{float(side?-12714-x:x),-4587,float(z),s,side?-yaw:yaw,0};
                    m.f=floorAt(m.x,m.y,m.z,m.y);
                    if(!m.f || fabs(m.y+4587)>0.1f)continue;
                    inspect(m,rows[side]);
                    if(!side && yaw==-1648){
                        m.a=-1637;
                        inspect(m,rows[side]);
                    }
                }
    }
    for(int side=0;side<2;side++){
        printf("side %d trials %d\n",side,rows[side].trials);
        for(auto &[label,r]:rows[side].best){
            printf("%s %d %.6f",label.c_str(),r.n,r.score);
            r.start.print();printf(" -> %d",r.k); r.result.print();puts("");
        }
    }
}
