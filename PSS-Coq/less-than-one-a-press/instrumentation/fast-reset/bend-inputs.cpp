// Static first-person deceleration screen. Check candidates again in JP.
#include "../late-1042/search/motion.h"
struct Observe {
    int prev=0;
    bool pair=false;
    void step(int,float,float,float,int,float,float) {prev=0;}
    void touch(int q,float r,int w,float,float,float) {
        if(prev==903 && q && r==50 && (w==1034||w==1038))pair=true;
        prev=q && r==50?w:0;
    }
};
int main(int argc,char** argv) {
    if(argc!=2){cerr<<"Usage: screen starts\n";return 1;}
    init();
    ifstream in(argv[1]);
    if(!in){cerr<<"Could not read start rows\n";return 1;}
    M m;
    int id,n=0;
    map<string,pair<double,string>> best;
    map<string,int> counts;
    while(in>>id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        ++n;
        bool via=false;
        string seq;
        Observe o;
        for(int k=1;k<=110 && fabs(m.s)>=280;k++){
            int w=frame(m,o);
            if(o.pair){printf("PAIR %d %d %s\n",id,k,seq.c_str());break;}
            if(w<0)break;
            if(w>0)seq+="."+to_string(w);
            if(w==1184)via=true;
            auto add=[&](string key,double score){
                ++counts[key];
                if(!best.count(key)||score<best[key].first){
                    ostringstream os;
                    os<<id<<" "<<k<<" "<<setprecision(10)<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<seq;
                    best[key]={score,os.str()};
                }
            };
            if(w==1026 && seq.find(".1201.1026")!=string::npos)add("early1026",k);
            if(w==1184)add("via1184."+to_string(m.a),-m.s);
            if(w==1189 && m.s>0)add("exit1189", -m.s);
            if(w==1201){
                float d=hypotf(m.x+1475.68677f,m.z+5293);
                add("turn1201."+to_string(m.a),d);
                if(m.s==329.69781494140625f)add("exact1201",d);
                if(m.s>=329.69781494140625f)add("fast1201",d);
            }
            if(m.s<=-315.69781494140625f && abs(int(s16(m.a-32650)))<4000)
                add("glance",hypotf(m.x-1353.2865f,m.z+5177.0386f));
            if(m.x<0||m.z>-3600)continue;
            float d=hypotf(max({0.f,1410-m.x,m.x-1620}), max({0.f,-5054-m.z,m.z+5005}));
            int diff=abs(int(s16(m.a+(m.s>0?20407:20407-32768))));
            string prefix=via?"via.":"skip.";
            if(m.s>=316.69781494140625f){
                add(prefix+"fast",d);
                add(prefix+"yaw",d+diff*.05);
                if(diff<=4096)add(prefix+"direction",d);
            }
            if(m.s>=307)add(prefix+"moderate",d);
            if(fabs(m.s)>=307 && diff<=4096)add(prefix+"either",d);
            if(d<150)add(prefix+"close",-m.s);
            if(d<200 && m.s>0)add(prefix+"angle",diff);
        }
    }
    cout<<"rows "<<n<<"\n";
    for(auto& [k,v]:best)cout<<k<<" "<<counts[k]<<" "<<v.first<<" "<<v.second<<"\n";
}
