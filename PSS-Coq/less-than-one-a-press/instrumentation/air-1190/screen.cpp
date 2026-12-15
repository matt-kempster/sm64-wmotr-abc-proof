#include "../late-1042/search/motion.h"
// Approximate fast42 departure. Recheck every reported example in JP.
M setup(int n,int a) {
    float x=-7536;
    float s=-n/32768.f-1;
    for(int yaw:{-2048,-4096,-6144}) {
        float w=s-(8192+yaw)/2048*1.1f;
        for(int i=0;i<4;i++)x+=w*sn(yaw)/4;
    }
    M m{x,-4587,4168,s-1,a,1790};
    frame(m);
    m.s=s;m.a=a;
    return m;
}
struct Q {
    int q=0,fl=0,hits=0,last=0;
    float x=0,z=0;
    void step(int i,float ax,float y,float az,int floor,float,float){
        q=i;fl=floor;x=ax;z=az;hits=0;
    }
    void touch(int,float,int w,float,float,float){++hits;last=w;}
};
void test(int n,int a,ostream& o){
    M m=setup(n,a),turn{};
    int tw=0,jw=0;
    for(int j=3627;j<=3750;j++){
        Q c;
        int w=frame(m,c);
        if(w>0){turn=m;tw=w;jw=j;}
        if(w==-1 && m.x>600 && m.x<1400 && m.z<-5100 && m.z>-6000){
            float d=ts[1034].x*m.x+ts[1034].z*m.z+ts[1034].o;
            o<<n<<' '<<a<<' '<<tw<<' '<<jw<<' '<<turn.x<<' '<<turn.z<<' '<<j<<' '<<c.q<<' '<<c.fl<<' '<<m.x<<' '<<m.y<<' '<<m.z<<' '<<m.s<<' '<<m.a<<' '<<d<<' '<<c.hits<<' '<<c.last<<'\n';
        }
        if(w<0) break;
    }
}
int main(int argc,char **argv){
    init();
    if(argc!=6) return 1;
    const int lo=atoi(argv[1]),hi=atoi(argv[2]),step=atoi(argv[3]);
    const int low=atoi(argv[4]),high=atoi(argv[5]);
    if(step<=0 || low>high || lo>hi) return 1;
    vector<string> out(high-low+1);
    #pragma omp parallel for schedule(dynamic)
    for(int a=low;a<=high;++a){
        ostringstream o;
        o<<setprecision(11);
        for(int n=lo;n<=hi;n+=step) test(n,a,o);
        out[a-low]=o.str();
    }
    for(auto& s:out) cout<<s;
}
