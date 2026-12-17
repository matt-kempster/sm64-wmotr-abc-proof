// Quantized departure speeds for three movements from either inner wall.
// Trace skips 1014 and stops on any unexpected turn.
#include "../late-1042/search/motion.h"
struct Track {
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if(prev==903 && q && r==50 && (id==1034||id==1038))pair=id;
        prev=q && r==50?id:0;
    }
};
int flip(int w,int h){return s16(2*ts[w].ang-h);}
constexpr float fast=376.783966064453125f;
struct Rec{
    int tries=0,turns=0,hits=0,kept=0,best=0;
    M start{},exit{},air{};
    void screen(M m){
        ++tries;
        M b=m;
        for(int i=0;i<3;i++){
            int w=frame(m);
            if((i<2 && w)||(i==2 && w!=1189 && w!=1190))return;
        }
        ++turns;
        M turn=m;
        for(int i=0;i<5;i++){
            Track o;
            int w=frame(m,o);
            if(o.pair){
                hits++;
                if(w==-1 && m.x>=919){
                    kept++;
                    if(!best||m.x>air.x){start=b;exit=turn;air=m;best=o.pair;}
                }
                return;
            }
            if(w)return;
        }
    }
};
int main(int argc,char**argv){
    init();
    assert(argc==2);
    int wall=stoi(argv[1]);
    auto &p=ts[wall];
    bool first=wall==1041||wall==1045;
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int n=43;n<=68;n++){
        float s=fast-(n-1);
        Rec r;
        // With h in a single outgoing bin, the two ends cover both
        // possible incoming bins. Use the table to center the Z search.
        for(int a=-14592;a<=-12400;a+=16)for(int h:{a,a+15}){
            int k=flip(1189,h);
            for(int q:{12,13}){
                if(s>320 && q==13)continue;
                if(s<=320 && q==12)continue;
                double dist=(s-(q==12?2.:28./13))*q*.987/4;
                double x=919-sn(h)*dist+(s+1)*sn(k)*2.96;
                double z=-5600.5-cs(h)*dist+(s+1)*cs(k)*2.96;
                auto &u=ts[1189];
                double tang=u.z*x-u.x*z;
                float center=(p.x*tang-u.z*(50-p.o))/(-p.x*u.x-p.z*u.z);
                if(center<(first?-5310:-5700)||center>(first?-4650:-5180))continue;
                for(int off=-600;off<=600;off++){
                    float zp=center+off/32.f;
                    if(zp<(first?-5285:-5675)||zp>(first?-4700:-5240))continue;
                    M m{(50-p.o-p.z*zp)/p.x,-1950,zp,-s-3,k,0};
                    m.f=floorAt(m.x,m.y,m.z,m.y);
                    if(m.f)r.screen(m);
                }
            }
        }
        #pragma omp ordered
        {
            printf("%d %d %d %d %d %d %d",wall,n,r.tries,r.turns,r.hits,r.kept,r.best);
            if(r.best){r.start.print();r.exit.print();r.air.print();}
            puts("");fflush(stdout);
        }
    }
}
