// Grant a position on the 1038 offset line and a backward velocity.
// This is a static ground-motion screen, not a controller replay.
#include "../late-1042/search/motion.h"
struct Trace {
    double distance=0,speed=0;
    int pair=0,last=0;
    void step(int,float,float,float,int f,float vx,float vz) {
        last=0;
        distance+=ts[f].y*.25*speed;
    }
    void touch(int q,float r,int w,float,float,float) {
        if(q && r==50 && last==903 && (w==1034||w==1038))pair=w;
        last=q && r==50?w:0;
    }
};
struct Best {
    double value=1e12;
    M start{},out{};
    void add(double d,M m,M n) {
        if(d<value){value=d;start=m;out=n;}
    }
    void show(const char *label) const {
        if(value==1e12)return;
        printf("%s %.8f",label,value);start.print();out.print();puts("");
    }
};
struct Run {
    long n=0,turn=0,aim=0,fast=0,pair=0,launch=0,inside=0;
    Best nearest,aimed,correction,mostWest;
    map<int,int> start,first;
    void test(M m,int h) {
        n++;
        M orig=m;
        Trace t;
        for(int j=1;j<=10;j++){
            t.speed=-m.s-1;
            int w=frame(m,t);
            if(w==0)continue;
            first[w]++;
            if(w!=1189&&w!=1190)return;
            assert(m.a==h && m.s>0);
            turn++;
            double gap=hypot(m.x-1889.306640625,m.z+5819.15185546875);
            nearest.add(gap,orig,m);
            if(h>=-14592 && h<=-13984){aim++;aimed.add(gap,orig,m);}
            // Project all pushes and rounding relative to the tabulated
            // direction. Use nominal speed magnitude for the distance.
            if(m.z<=-6168+227./134*(m.x-1683)){
                inside++;
                double u=m.x-double(orig.x)+t.distance*sn(orig.a);
                double v=m.z-double(orig.z)+t.distance*cs(orig.a);
                correction.add(-(v+.8*u),orig,m);
            }
            if(-sn(m.a)*(m.s-1)>300) {
                fast++;
                mostWest.add(gap,orig,m);
            }
            M outer=m;
            for(int k=1;k<=8;k++){
                Trace f;
                int event=frame(m,f);
                if(f.pair){
                    pair++;launch+=event==-1;
                    printf("hit %d %d %d %d",j,k,f.pair,event);
                    orig.print();outer.print();m.print();puts("");
                    return;
                }
                if(event!=0)break;
            }
            return;
        }
        first[0]++;
    }
};
int main() {
    init();
    for(int band:{0,1}){
        Run res;
        long sites=0;
        auto face=ts[1038];
        for(int x=656;x<=1041;x++){
            float z=(50-face.o-x*face.x)/face.z;
            float y;int f=floorAt(x,-2180,z,y);
            assert(f && y>=-2600 && y<=-2150);
            res.start[f]++;
            assert(z+.8*(x-1041)<=-5644);
            sites++;
            for(int i=band?326:310;i<=(band?380:324);i+=2){
                // At the last yaw of each aligned block of 16, the incoming bin changes. Both output
                // tests share a bin, but the pre-turn movement differs.
                for(int a=-16384;a<-9216;a+=16) for(int l:{0,15}){
                    int h=a+l;
                    res.test({float(x),y,z,-(i+.55712890625f),-21650-h,f},h);
                }
            }
        }
        cout<<"band "<<band<<" sites "<<sites<<" tests "<<res.n<<" turns "<<res.turn
            <<" within plane limit "<<res.inside<<" aimed "<<res.aim<<" west "<<res.fast
            <<" pair "<<res.pair<<" launch "<<res.launch<<endl;
        for(auto [f,n]:res.start)cout<<"floor "<<f<<":"<<n<<" ";
        cout<<endl;
        for(auto [w,n]:res.first)cout<<w<<":"<<n<<" ";
        cout<<endl;
        res.nearest.show("nearest");
        res.aimed.show("aimed");
        res.mostWest.show("west");
        res.correction.show("negative of largest projection");
    }
}
