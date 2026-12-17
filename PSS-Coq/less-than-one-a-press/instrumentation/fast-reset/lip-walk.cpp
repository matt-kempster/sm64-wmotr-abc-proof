// Neutral ground return after a validated flat-side kick and lock.
#include "../late-1042/search/motion.h"
struct Contacts{
    int prev=0, pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(q&&r==50&&prev==903&&(w==1034||w==1038))pair=w;
        prev=q&&r==50?w:0;
    }
};
int main(int argc,char **argv){
    init();
    assert(argc==2);
    ifstream in(argv[1]);
    assert(in);
    string line;
    cout<<setprecision(10);
    while(getline(in,line)){
        istringstream row(line);
        int id,h,off,x,y,k;
        M m;
        if(!(row>>id>>h>>off>>x>>y>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f))return 1;
        for(int j=1;j<=155&&fabsf(m.s)>=220;++j){
            Contacts c;
            int w=frame(m,c);
            if(w||c.pair)
                cout<<id<<" "<<k+j<<" "<<w<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s
                    <<" "<<m.a<<" "<<m.f<<" "<<c.pair<<"\n";
            if(w<0)break;
        }
    }
}
