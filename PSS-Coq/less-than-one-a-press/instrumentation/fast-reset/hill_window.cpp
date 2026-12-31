// Compare the recovery windows against PSS's four-step ground calculator.
// Inputs here include artificial wall starts. No reachability is inferred.
#include "../late-1042/search/motion.h"

static double inward(bool east,double x,double z) {
    return east?(563*x+137*z)/580:-(964*x+277*z)/1003;
}
static double gap(bool east,double x,double z) {
    return -inward(east,x,z)+(east?-3635356./580-49.93:7369493./1003-49.98);
}
static double plane(int id,double x,double z) {
    const auto &t=ts[id];
    return -(t.x*x+t.z*z+t.o)/t.y;
}
static double sq(double a,double b) {return a*a+b*b;}

static void trace(const string &path,const string &action,int peak) {
    ifstream fin(path);
    string line;
    assert(getline(fin,line));
    int count=0,fast=0,last=0;
    double top=-8192,high=-1e6,entry=-1e6,err=0;
    while(getline(fin,line)) {
        istringstream is(line);
        string s;
        vector<string> a;
        while(getline(is,s,',')) a.push_back(s);
        int i=stoi(a[0]),id=stoi(a[2]);
        if(a[1]!=action) continue;
        double x=stod(a[3]),y=stod(a[4]),z=stod(a[5]),u=stod(a[9]),v=stod(a[10]);
        double h=plane(id,x,z);
        err=max(err,abs(h-y));
        if(y>top) {last=i;top=y;}
        high=max(high,sq(u,v)+20*(h+3879));
        entry=max(entry,sq(u,v)+20*(y+3879.4));
        count++;
        fast+=sq(u,v)>20.25;
    }
    cout<<path<<" slide snapshots "<<count<<" above 4.5 "<<fast<<" highest "<<top
        <<" sample "<<last<<" largest level offset "<<err<<" largest total "<<high<<" max over threshold "<<entry<<endl;
    assert(count>0 && err<.4 && high<0 && entry<0 && last==peak);
}

static void window(bool east) {
    const int face=east?1420:1416,n=east?6:7;
    const auto &t=ts[face];
    const float slope=10.f*sqrtf(t.x*t.x+t.z*t.z);
    const float gx=slope*sn(t.ang),gz=slope*cs(t.ang);
    const double bound[]={.10,-.26,-.51,-.65,-.69,-.63,-.48,-.20};
    long long starts=0,steps=0;
    double worst=-1e6,axis=-1e6,loss=1e6,clearance=1e6,err=0,normerr=0;
    for(int zi=east?-12000:-11540;zi<=(east?-11924:-11460);zi++)
    for(double pad:{.002,.02,.05,.09,.12}) {
        float Z=zi*.25f;
        float X=east?(-3635356.-137*Z-(50+pad)*hypot(563.,137.))/563:
            (-7369493.-277*Z+(50+pad)*hypot(964.,277.))/964;
        float H;
        if(floorAt(X,-3878,Z,H)!=face || gap(east,X,Z)<0 ||
           gap(east,X,Z)>.2 || H< -3880.3 || H> -3878.5) continue;
        for(int a=0;a<65536;a+=128) {
            if(inward(east,4*sn(a),4*cs(a))>.1) continue;
            for(int c=0;c<18;c++) {
                float x=X,z=Z,y=H,u=4*sn(a),v=4*cs(a);
                starts++;
                for(int j=1;j<=n;j++) {
                    const float m=c==0?0.f:1.f;
                    const int dir=c==17?((a+j*12345)&65535):4096*c;
                    float f=.98f+m*cs(dir)*.02f;
                    const double h=plane(face,x,z),r0=sq(u,v),x0=x,z0=z;
                    assert(abs(y-h)<=.4);
                    assert(east ? (-5835<=x && x<=-5727 && -3049<=z && z<=-2932) :
                                  (-6833<=x && x<=-6699 && -2946<=z && z<=-2804));
                    float old=sqrtf(u*u+v*v);
                    float A=u+v*m*sn(dir)*.05f;
                    float B=v-A*m*sn(dir)*.05f;
                    float raw=sqrtf(A*A+B*B);
                    assert(raw>0);
                    double r=double(old)/raw,k=double(m)*sn(dir)/20;
                    assert(.998<=r && r<=1.002);
                    float p=(A*old/raw+gx)*f,q=(B*old/raw+gz)*f;
                    double U=p/double(f)-gx,V=q/double(f)-gz;
                    err=max({err,abs(U-(u+v*k)*r),abs(V-(v-(u+v*k)*k)*r)});
                    normerr=max(normerr,sq(U,V)-r0);
                    axis=max(axis,inward(east,p,q));
                    assert(inward(east,p,q)<=bound[j]);
                    for(int i=1;i<=4;i++) {
                        x+=t.y*(p*.25f); z+=t.y*(q*.25f);
                        assert(wall(x,y+30,z,24,i)==0);
                        assert(wall(x,y+60,z,50,i)==0);
                        assert(floorAt(x,y,z,y)==face);
                    }
                    assert(abs(x-x0)<=abs(p)+.01 && abs(z-z0)<=abs(q)+.01);
                    assert(abs(y-plane(face,x,z))<=.4);
                    clearance=min(clearance,gap(east,x,z));
                    const double dh=plane(face,x,z)-h;
                    worst=max(worst,20*dh+2*(gx*double(p)+gz*double(q)));
                    loss=min(loss,r0-sq(p,q)-20*dh);
                    steps++;
                    u=p;v=q;
                }
            }
        }
    }
    cout<<(east?"east":"west")<<" starts "<<starts<<" steps "<<steps
        <<" largest inward "<<axis<<" min gap "<<clearance<<" max residual "<<worst
        <<" min loss "<<loss<<" max turn error "<<err<<" max squared error "<<normerr<<endl;
    assert(starts>0 && clearance>=0 && worst<=.1 && loss>=(east?2.7:2.3) && err<=.001 && normerr<=.04);
}

int main() {
    init();
    cout<<setprecision(10);
    trace("../../instrumentation/fast-reset/glance1067.csv","butt slide",6704);
    trace("../../instrumentation/fast-reset/rail783_trace.csv","stomach slide",6709);
    trace("../../instrumentation/fast-reset/west_crest.csv","stomach slide",6733);
    window(true);window(false);
}
