#include "../late-1042/search/motion.h"
// Reuse the archive and final-walk enumerators, with no injected headings.
// The previous program's main is never called here.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
namespace bank {
#include "west1509.cpp"
}
#pragma GCC diagnostic pop

struct Probe : bank::Pair {
    bool inner=false, outer=false, entry=false;
    void touch(int q,float r,int id,float x,float z,float y){
        bank::Pair::touch(q,r,id,x,z,y);
        if(!q || r!=50)return;
        inner |= id==1026 || id==1022;
        outer |= id==1184 || id==1196;
        entry |= id==1201 || id==1202;
    }
};
struct Stats {
    long n=0;
    float best=-1;
    string row;
    void see(float key,const bank::Seed &b,int t,M m,int w,int a,int h,int r,int final,int at){
        ++n;
        if (key<best)return;
        ostringstream ss;
        ss<<setprecision(10)<<b.batch<<" "<<b.id<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "
          <<m.s<<" "<<m.a<<" "<<m.f<<" "<<w<<" "<<a<<" "<<h<<" "<<r<<" "<<final<<" "<<at;
        if(key>best || ss.str()<row){best=key;row=ss.str();}
    }
};
int main(int argc,char** argv){
    init();
    auto all=argc==1?bank::inputs():bank::rear(string(argv[1])=="bend");
    cerr<<"rows "<<all.size()<<endl;
    map<string,Stats> tally;
    #pragma omp parallel
    {
        map<string,Stats> local;
        #pragma omp for schedule(dynamic,32)
        for(int i=0;i<(int)all.size();++i){
            const auto &b=all[i];
            auto m=b.m;
            bool touched=false, came=false, inner=false, turned=false, direct=false;
            int entry=0, a=0, in=0, last=0, at=0;
            for(int t=b.t+1;t<=3750 && fabsf(m.s)>=280;t++){
                Probe obs;
                int w=frame(m,obs);
                auto count=[&](const string &label){
                    local[label].see(fabsf(m.s),b,t,m,w,entry,a,in,last,at);
                };
                if(obs.pair)count("pair");
                if(obs.outer || w==1184 || w==1196){
                    if(came)count("outerAfterEntry");
                    if(turned)count("outerAfterInner");
                    if(direct)count("directOuter"+to_string(w));
                    break;
                }
                if(obs.entry && !touched){touched=true;count("entryTouch");}
                if(!came && (w==1201 || w==1202)){
                    entry=w;a=m.a;at=t;came=true;
                    count("turn"+to_string(entry));
                    direct=(m.s>=306 && w==1201);
                    if(m.s>=306){
                        count("fast"+to_string(w)+"."+to_string(m.a));
                    }
                    if(m.s>0 && m.a>=18833 && m.a<=19311)count("glanceHeading");
                    if(m.s>0 && m.a>=18833 && m.a<=19500)count("widerHeading");
                }
                if(obs.inner && !inner){
                    inner=true;
                    count(came?"innerAfterEntry":"innerSkipEntry");
                }
                if((w==1022||w==1026) && !turned){
                    turned=true;in=w;
                    count(came?"innerTurnAfterEntry":"innerTurnSkipEntry");
                    if(direct)count("directInner"+to_string(w));
                }
                if(w>0)last=w;
                if(w<0){
                    if(w< -1){
                        if(came || inner)count("unsupported");
                        break;
                    }
                    if(!came && !inner && !touched)break;
                    string tag=turned?"afterInnerTurn":inner?"afterInnerBrush":came?"afterEntry":"afterEntryBrush";
                    count(tag);
                    if(came)count(tag+"Via"+to_string(entry));
                    if(fabsf(m.s)>=306){
                        count("fastDrop");
                        if(m.s*sn(m.a)<0)count("fastWest");
                        if(hypotf(m.x-1222,m.z+5667)<1100)count("fastNear");
                        local["closestFast"].see(20000-hypotf(m.x-1222,m.z+5667),b,t,m,w,entry,a,in,last,at);
                    }
                    if(m.s*sn(m.a)<0)count(tag+"West");
                    break;
                }
            }
        }
        #pragma omp critical
        for(auto &[label,q]:local){
            auto &r=tally[label];
            if(q.best>r.best || (q.best==r.best && q.row<r.row)){r.best=q.best;r.row=q.row;}
            r.n+=q.n;
        }
    }
    for(const auto &[l,s]:tally)cout<<l<<" "<<s.n<<" "<<s.row<<"\n";
}
