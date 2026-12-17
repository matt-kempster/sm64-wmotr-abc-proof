// Screen only the fast, continuously decelerating segment after the mouth.
#include "../late-1042/search/motion.h"
struct Trace {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int w,float,float,float){
        if(prev && q && r==50 && (w==1034||w==1038))pair=true;
        prev=q && r==50 && w==903;
    }
};
struct Best {
    int n=0;
    float err=1e9;
    string row;
};
int main(int argc,char **argv){
    init();
    for(int f=1;f<argc;f++){
        ifstream input(argv[f]);
        assert(input.good());
        map<string,Best> records;
        int count=0;
        string label;
        int id,yaw,x,y,v,d,n;
        M m{};
        while(input>>id>>label>>yaw>>x>>y>>v>>d>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
            ++count;
            assert(id==count && n==3639);
            int last=0;
            for(int k=n+1;k<=3750 && abs(m.s)>=260;k++){
                Trace trace;
                int w=frame(m,trace);
                if(trace.pair) cout<<"pair "<<id<<" "<<k<<"\n";
                if(w<0)break;
                if(w)last=w;
                auto add=[&](string name,float err){
                    auto& b=records[name];
                    ++b.n;
                    if(err>=b.err)return;
                    b.err=err;
                    ostringstream s;
                    s<<setprecision(10)<<id<<" "<<k<<" "<<last<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f;
                    b.row=s.str();
                };
                if(w==1044||w==1189||w==1041||w==1186||w==1184||w==1190)
                    add(to_string(w)+(m.s>0?"plus":"minus"),-abs(m.s));
                if(m.x<0||m.x>3000||m.z<-7400||m.z>-4200) continue;
                if(m.s<=0)continue;
                add("positive",-m.s);
                if(m.a>=-16384 && m.a<0){
                    double dist=hypot(m.x-1889.306641,m.z+5819.151855);
                    int err=abs(m.a+14033);
                    add("westward",-m.s);
                    add("heading",err);
                    add("position",dist);
                    if(err<256)add("aim",dist);
                }
            }
        }
        cout<<argv[f]<<" "<<count<<"\n";
        for(auto &[name,b]:records)cout<<name<<" "<<b.n<<" "<<b.err<<" "<<b.row<<"\n";
    }
}
