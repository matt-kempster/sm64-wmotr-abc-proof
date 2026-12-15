// Filter controller-derived starts with static first-person deceleration.
// This screen ends at the first non-ground move. Replay candidates in JP.
#include "../late-1042/search/motion.h"
struct Contact {
    bool pair=false,outer=false;
    int rail=0,w44=0;
    void step(int q,float x,float y,float z,int f,float vx,float vz) {
        outer=false;
        if (f==888 || f==889 || f==1180 || f==1181 || f==1043)
            rail=f;
    }
    void touch(int q,float r,int w,float,float,float){
        if(q && r==50 && outer && w==1034) pair=true;
        outer=q && r==50 && w==903;
        if(w==1044 || w==1049) w44=w;
    }
};
int main() {
    init();
    M m;
    int k,j,x,y,u,v,n;
    string name;
    int total=0,pairs=0,deck=0,ref=0,back=0,negative=0,first=0,second=0,third=0;
    cout<<setprecision(11);
    while(cin>>k>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        total++;
        int atop=0,touch=0,turn=0,chain=0;
        for(int t=n+1;t<=3795;t++) {
            M prev=m;
            Contact c;
            int w=frame(m,c);
            if(c.rail) atop=c.rail;
            if(c.pair) pairs++;
            if(c.w44) touch=t;
            if(w>0 && chain) {
                if(w==1186 && chain==1) {
                    first++;
                    chain=2;
                } else if(w==1041 && chain==2) {
                    second++;
                    chain=3;
                } else if(w==1189 && chain==3) {
                    third++;
                    chain=4;
                } else chain=0;
                if(chain>=3) {
                    cout<<k<<' '<<t<<' '<<w<<' '<<atop<<' '<<touch<<' '<<turn<<" 0 ";
                    prev.print();
                    m.print();
                    cout<<'\n';
                }
            }
            if(w==1044 || w==1049) {
                turn=t;
                if(m.s*cs(m.a)<0) {
                    back++;
                    if(m.s<0) { negative++; chain=1; }
                    cout<<k<<' '<<t<<" 1044 "<<atop<<' '<<touch<<' '<<turn<<" 0 ";
                    prev.print();
                    m.print();
                    cout<<'\n';
                }
            }
            if(w<0 || t==3795) {
                if(atop) deck++;
                if(turn) ref++;
                if(w==-1 || atop || c.pair) {
                    cout<<k<<' '<<t<<' '<<w<<' '<<atop<<' '<<touch<<' '<<turn<<' '<<c.pair<<' ';
                    prev.print();
                    m.print();
                    cout<<'\n';
                }
                break;
            }
        }
    }
    cerr<<total<<" starts, "<<pairs<<" pairs, "
        <<deck<<" rail, "<<ref<<" turns, "<<back<<" turns with decreasing Z\n";
    cerr<<negative<<" negative, "<<first<<" then 1186, "<<second<<" then 1041, "<<third<<" then 1189\n";
}
