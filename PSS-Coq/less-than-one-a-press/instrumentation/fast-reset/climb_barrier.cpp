// Stress the local hypotheses of ClimbRoute on the two sides of the
// strip. These are hypothetical low-speed samples, not controller starts.
// Both the brush and reflection response are compared when a final hit
// occurs. The discrete scan is independent of the continuous Rocq proof.
#include "../late-1042/search/motion.h"

static double w(bool east, double x, double z) {
    return east ? (563*x+137*z)/580 : -(964*x+277*z)/1003;
}
static double gap(bool east, double x, double z) {
    return -w(east,x,z)+(east ? -3635356./580-49.93 : 7369493./1003-49.98);
}
static double potential(double v) {
    return pow(max(0.,v-.1),2)/.64;
}
struct Count {
    long long rise=0,riseZ=0,overUpReset=0;
    double maxRise=-999,maxRiseZ=-999,maxDz=-999,peakAfter=0;
    long long tests=0, eligible=0, safe=0, contacts=0, changes=0;
    long long overspeed=0, missed=0, unsafe=0, overUp=0, overRef=0, overRefUp=0;
    double maxError=0, maxHeight=-8192, maxOut=-1000;
};
static void trial(Count &c,bool east,float X,float Z,float speed,int yaw,int input,float m) {
    float h;
    int id=floorAt(X,-3860,Z,h);
    assert(id==1420 || id==1416 || id==1412 || id==1407 || id==1405 || id==1411);
    auto &t=ts[id];
    float x=X,z=Z,a=speed*sn(yaw),b=speed*cs(yaw);
    const double from=h;
    const double D=gap(east,x,z), W=w(east,a,b);
    if (D<0 || a*double(a)+b*double(b)>20.25) return;
    ++c.tests;
    const bool valid=D>=potential(W);
    float vx=a,vz=b;
    const float loss=m*cs(input)*.02f+.98f;
    float old=sqrtf(vx*vx+vz*vz);
    vx+=vz*m*sn(input)*.05f;
    vz-=vx*m*sn(input)*.05f;
    float turned=sqrtf(vx*vx+vz*vz);
    float slope=10.f*sqrtf(t.x*t.x+t.z*t.z);
    float gx=slope*sn(t.ang),gz=slope*cs(t.ang);
    vx=(vx*old/turned+gx)*loss;
    vz=(vz*old/turned+gz)*loss;
    double r=old/double(turned),k=double(m)*sn(input)/20;
    double ex=vx/double(loss)-(a+b*k)*r-gx;
    double ez=vz/double(loss)-(b-(a+b*k)*k)*r-gz;
    c.maxError=max({c.maxError,abs(ex),abs(ez)});
    assert(r>=.998 && r<=1.002 && c.maxError<=.001);
    const double v=w(east,vx,vz);
    int last=0;
    bool hit=false;
    for(int q=1;q<=4;q++) {
        x+=ts[id].y*(vx*.25f);
        z+=ts[id].y*(vz*.25f);
        int lower=wall(x,h+30,z,24,q);
        assert(!lower);
        last=wall(x,h+60,z,50,q);
        if(last) {
            assert(east ? last==1066||last==1067 : last==1128||last==1129);
            hit=true;
        }
        float y;
        id=floorAt(x,h,z,y);
        assert(id && abs(y-h)<5);
        h=y;
    }
    c.maxHeight=max(c.maxHeight,double(h));
    if(hit) ++c.contacts;
    const double d=gap(east,x,z);
    const double dz=Z-double(z);
    bool canTouch=D<37 && D<=.04+max(v,.245*v);
    if(hit && !canTouch) ++c.missed;
    if(valid) {
        ++c.safe;
        if(hit) ++c.unsafe;
    }
    assert(dz<=max(0.,1.35-vz));
    if(!canTouch) {
        assert(d>=0 && D-d<=max({0.,v+.01,.98*v+.01}));
        assert(dz<=max(0.,.2-vz));
    }
    assert(D-d<=6.5 && d-D<=6.5);
    if(vx*double(vx)+vz*double(vz)<=20.25) {
        ++c.eligible;
        if(valid && d<potential(v)) ++c.unsafe;
    } else {
        ++c.overspeed;
        if(h>from) ++c.rise;
        c.maxRise=max(c.maxRise,h-from);
        if(dz>0) {
            ++c.overUp;
            if(last) ++c.overUpReset;
            if(h>from) ++c.riseZ;
            c.maxRiseZ=max(c.maxRiseZ,h-from);
            c.maxDz=max(c.maxDz,dz);
            c.peakAfter=max(c.peakAfter,hypot(double(vx),double(vz)));
        }
    }
    if(last) {
        int heading=s16(2*ts[last].ang-angle(vz,vx)+32768);
        float scale=max(4.,.9*sqrtf(vx*vx+vz*vz));
        double vx2=scale*sn(heading),vz2=scale*cs(heading);
        if(vx2*vx2+vz2*vz2<=20.25) {
            ++c.changes;
            double out=w(east,vx2,vz2);
            c.maxOut=max(c.maxOut,out);
            if(out>.1 || d<0) ++c.unsafe;
        } else { ++c.overRef; if(dz>0) ++c.overRefUp; }
    }
}
int main() {
    init();
    for(bool east:{true,false}) {
        Count c;
        for(float z:{-2925.f,-2942.5f,-2959.f})
        for(double g:{.002,.25,.75,2.,4.,10.,20.,36.,40.,60.}) {
            double d=g+50;
            float x=east ? (-3635356.-137*z-d*hypot(563.,137.))/563 :
                           (-7369493.-277*z+d*hypot(964.,277.))/964;
            for(float s:{1.5f,4.f,4.49f})
            for(int a=0;a<65536;a+=16) {
                trial(c,east,x,z,s,a,0,0);
                for(int t=-16384;t<=16384;t+=4096) trial(c,east,x,z,s,a,t,1);
            }
        }
        cout<<(east?"east":"west")<<" polls "<<c.tests<<", unreflected under cap "<<c.eligible
            <<", over cap "<<c.overspeed<<" (negative Z travel "<<c.overUp<<")"
            <<", gained Y "<<c.rise<<" both "<<c.riseZ<<" last touches "<<c.overUpReset<<" high dY "<<c.maxRise<<" high dY on -z "<<(c.overUp?to_string(c.maxRiseZ):"n/a")<<" dz "<<(c.overUp?to_string(c.maxDz):"n/a")<<" peak speed "<<(c.overUp?to_string(c.peakAfter):"n/a")
            <<", reflected over cap "<<c.overRef<<" (negative Z travel "<<c.overRefUp<<")"
            <<", separated starts "<<c.safe
            <<", touched "<<c.contacts<<", last hits under reflected cap "<<c.changes
            <<", max inward after "<<c.maxOut<<", max residual "<<c.maxError
            <<", missed "<<c.missed<<", violations "<<c.unsafe<<endl;
        assert(c.tests>0 && c.contacts>0 && c.changes>0 && !c.missed && !c.unsafe);
    }
}
