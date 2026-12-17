// Ground motion after a fast rear reset. See fast1205.md.
#include "../late-1042/search/motion.h"
struct Observer {
    bool outer=false;
    void step(int,float,float,float,int,float,float){}
    void touch(int,float,int w,float,float,float){
        outer |= (w==1195 || w==1205);
    }
};
struct Results {
    map<string,long> counts;
    map<string,pair<double,string>> best;
    void combine(const Results& r){
        for(auto &[k,n]:r.counts)counts[k]+=n;
        for(auto &[k,b]:r.best)if(!best.count(k)||b<best.at(k))best[k]=b;
    }
    void show(){
        for(auto&[k,n]:counts){
            cout<<k<<" "<<n;
            if(best.count(k))cout<<" "<<setprecision(11)<<best[k].first<<" "<<best[k].second;
            cout<<"\n";
        }
    }
    void run(int id,M m){
        float initialX=m.x,initialS=m.s;
        counts["total"]++;
        int first=0,second=0;
        Observer o;
        for(int j=1;j<=65&&fabsf(m.s)>=310;j++){
            o.outer=false;
            int w=frame(m,o);
            auto add=[&](string key,double score){
                counts[key]++;
                if(!best.count(key)||score<best.at(key).first){
                    ostringstream os;os<<setprecision(11)<<id<<" "<<initialX<<" "<<initialS<<" step "<<j<<" "<<first<<" "<<second<<" "<<w<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a;
                    best[key]={score,os.str()};
                }
            };
            if(o.outer)add("outer_push",-fabsf(m.s));
            if(w<0)break;
            if(w==1205||w==1195)add("outer_turn",-m.s);
            if(w&&!first){first=w;continue;}
            if(w&&!second){
                second=w;
                add("second."+to_string(first)+"."+to_string(second),m.s);
                if(first==1135 && second==1007){
                    assert(m.a==9468);
                    add("cornerZ",-m.z);
                    add("cornerGap",m.x+1672.00342006-(m.z+4417.)*sn(m.a)/cs(m.a));
                }
                if((first==1135||first==1136)&&(second==1008||second==1009)){
                    assert(m.a==1532);
                    add("westX",m.x);
                    add("line",m.x+1720.-(m.z+3962.75)*sn(m.a)/cs(m.a));
                }
            }
            if(m.s>=0 || m.z> -2900 || m.x> -500)continue;
            double d=hypot(m.x+1720.,m.z+3962.75);
            if(m.s<=-337.7767333984375f)add("fast",d);
            if(m.a==1532){
                add("aim",d);
                if(m.s<=-337.7767333984375f)add("aimfast",d);
                if(d<400)add("in400",m.s);
            }
        }
    }
};
// Real straight segment with the game table slope. At the departure point
// require n1008 dot p + o <= 50 and z <= -3419. The bound does not assume
// that an arbitrary set of overlapping pushes always has these properties.
static void bounds(){
    const auto& a=ts[1008];const auto& b=ts[1205];
    double x0=(50.-a.o+3419.*a.z)/a.x;
    double x1=(50.-b.o+4417.*b.z)/b.x;
    const auto& c=ts[1007];
    double speedRatio=double(sn(9468))/cs(9468);
    double cutoff=((50.-c.o)/c.x-x1-4417*speedRatio)/(c.z/c.x+speedRatio);
    cout<<setprecision(12)<<"1007 cutoff "<<cutoff<<" slope "<<speedRatio<<"\n";
    cout<<setprecision(12)<<"extremes "<<x0<<" "<<x1<<"\n";
    for(int h=0;h<16384;h+=16){
        double slope=double(sn(h))/cs(h);
        double gap=x0-998*slope-x1;
        if(h==1520 || h==1920 || h==1984 || gap<=0)
            cout<<h<<" "<<slope<<" at target X "<<x0-543.75*slope<<" miss at outer end "<<gap<<"\n";
        if(gap<=0)break;
    }
}
int main(int argc,char** argv){
    init();
    if(argc==2&&string(argv[1])=="bounds"){bounds();return 0;}
    Results all;
    if(argc==2&&string(argv[1])=="grid"){
        #pragma omp parallel
        {
            Results local;
            #pragma omp for schedule(dynamic,1)
            for(int q=0;q<=224;q++)
                for(int x=-6970*4;x<=-5740*4;x++)
                    local.run(q,{x/4.f,-4587,6475,-383.7767333984375f+q/32.f,0,1795});
            #pragma omp critical
            all.combine(local);
        }
        all.show();
        return 0;
    }
    if(argc==2){
        ifstream f(argv[1]);assert(f);
        M m;int id;
        while(f>>id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)all.run(id,m);
    }else{
        for(int i=0;i<2;i++){
            Results side;
            int left=i?-5973:-6947,right=i?-5767:-6741;
            #pragma omp parallel
            {
                Results r;
                #pragma omp for schedule(dynamic,1024)
                for(int j=left*2048;j<=right*2048;j++)
                    r.run(j,{j/2048.f,-4587,6475,-383.7767333984375f,0,1795});
                #pragma omp critical
                side.combine(r);
            }
            side.show();
        }
        return 0;
    }
    all.show();
}
