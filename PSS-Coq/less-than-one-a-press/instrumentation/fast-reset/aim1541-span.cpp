// Can any first bounce on the long finishing slope lead to BBMaths's low disk
// from an aligned slide on one of the fast 1541 returns?  No input substitution
// or game state is run. Every calculation below is an outer bound.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main old_aimstarts_main
#include "aimstarts.cpp"
#undef main
#pragma GCC diagnostic pop

#define PSS_BACK1585_LIBRARY
#include "back1585.cpp"

namespace sweep1541 {
constexpr double loY=-1945,hiY=-1938;
// Yaw is the upper absolute value on the west. East starts are +7900..8050.
struct Start { int yaw; double z,v0,v1; bool east=false; };
struct Row { int p,n,k; double z0,z1,gate; };
vector<Row> rows;
// Enclose the rounded wall test with a rectangle of inputs.
// At a probe every face tests the original position. Count all of them.
bool maybe(const Tri& t,I x,I y,I z){
    // Every wall in motion.h is indexed only in 128-unit cells reached
    // by its vertex rectangle padded by 80. Include a full extra cell.
    int l=8192,u=-8192,b=8192,a=-8192;
    for(auto v:t.v){l=min(l,v.x);u=max(u,v.x);b=min(b,v.z);a=max(a,v.z);}
    if(x.l>u+211||x.h<l-211||z.l>a+211||z.h<b-211)return false;
    y=I(max(y.l,float(t.low)),min(y.h,float(t.high)));
    if(y.l>y.h)return false;
    I d=x*t.x+y*t.y+z*t.z+t.o;
    if(d.l>50||d.h< -50)return false;
    I axis=t.proj?z*(-1):x;
    for(int j=0;j<3;j++){
        I side=(t.h[j]-y)*t.du[j]-(t.u[j]-axis)*t.dh[j];
        if(t.pos?side.l>0:side.h<0)return false;
    }
    return true;
}
void walls(){
    // Once under the high posts, any probe at Z >= -1500 preserves
    // min(Z,4000), even allowing many simultaneous negative pushes.
    // On the east, count W from X=600 to -4600 while Z >= -2775.
    vector<const Tri*> adverse;
    for(auto& t:ts)if(t.id && abs(t.y)<=.01 && t.low<=-1750 &&
                          (t.z<0||t.x<0))adverse.push_back(&t);
    int latest=8192,left=8192;
    for(int i=-8192;i<8192;i+=32)for(int j=-8192;j<8192;j+=32){
        I x(i,i+32),z(j,j+32);
        double minusZ=0,minusX=0,lateZ=0;
        if(j+32< -2775&&i+32<2580)continue;
        for(auto t:adverse){
            if(!maybe(*t,x,{-11000,-1750},z))continue;
            if(t->z<0)minusZ+=ceil(-100*t->z+.01);
            if(t->x<0)minusX+=ceil(-100*t->x+.01);
            if(t->z<0&&t->low<=-2000)lateZ+=ceil(-100*t->z+.01);
        }
        if(lateZ&&j+32>=-1500){
            latest=min(latest,j);
            assert(j-lateZ>=4000);
        }
        // A trajectory with nonnegative X motion stays east after update two.
        if(i+32>=2580)assert(!minusX);
        if(j+32< -2775||i+32< -4600)continue;
        if(minusZ)assert(j-minusZ>=-2775);
        if(minusX&&i+32> -4600)left=min(left,i-int(minusX));
    }
    assert(left>=600);
    printf("adverse walls %zu first later -Z band %d east -X minimum %d\n",
        adverse.size(),latest,left);
}
void geometry() {
    for(int a=0;a<=32768;a+=16) {
        if(a)assert(cs(a-16)>=cs(a));
        assert(cs(a)==cs(-a));
    }
    for(int id:{1410,1417,1585}) {
    auto&t=ts[id];
    assert(t.x==0);
    for(auto w:t.v) assert(w.x>=-6869&&w.x<=-5845&&w.z>=-1778&&w.z<=3047);
    for(int z=-1778;z<=3047;z++){
        double plane=-4034.-456.*(z+1778)/4825;
        assert(fabs(t.floor(-6869,z)-plane)<.002);
    }
    }
    for(auto& t:ts)if(t.id&&abs(t.y)<=.01)
        assert(abs(t.x)<=1.000001&&abs(t.z)<=1.000001);
    // First allow every quarter of every potential contact. Clip by the
    // height of the triangle and the height after n completed movements.
    for(int p=1;p<=196;p++) for(int n=1;n<=28;n++){
        if(p<=76) continue; // the first 19 movements cannot descend 2089.
        double rise=39.5*n-2*n*n;
        double lo=max({-4490.01,loY+741-18.75*p-.5,-4424.5-rise});
        double hi=min({-4033.99,hiY+741-18.75*p+80.5,-4369.5-rise});
        if(hi<lo)continue;
        double z0=3047-(hi+4490)*4825./456-1.1,z1=3047-(lo+4490)*4825./456+1.1;
        for(int k=1;k<n;k++){
            double rise=39.5*k-2*k*k;
            if(hi+rise+4587+2<500)continue;
            double dz=((498-rise)*4825.-2905)/456-2.001;
            if(min(dz,4060-z1)>k*320.+500)continue;
            rows.push_back({p,n,k,z0,z1,dz});
        }
    }
}
// In static mode the earlier +Z screen (bands) grants *every* wall
// impulse in each probe. The three possible positive bands are capped
// below -1689, in [4060,4416], and above 5900. Contract them before
// bounding the Z progress. No X allowance is needed on this branch.
bool maxZ(int yaw,Row h,double v) {
    double z=0;
    for(int i=1;i<=h.n;i++) {
        int a=max(0,yaw-513*min(h.k,i)-15)&~15;
        double speed=v+.16*i;
        if(i<=h.k)z+=speed*max(0.f,cs(a));
        else z+=a<1024?sqrt((speed*speed+100)*1.000001):
            speed*max(0.f,cs(a))+10.*fabs(sn(a));
        if(i==h.k&&z+max(0.,-1689-h.z0)+1<min(h.gate,4060-h.z1))return false;
    }
    return z+356+max(0.,-1689-h.z0)+1+h.z1>=5653;
}
struct Cap { double gap=1e8; int p=-1,n=0,k=0,yaw=0; double v=0; };
Cap price(Row h,Start s){
    int b=(h.p+3)/4;
    Cap c;
    assert(b<=47&&7900-513*b>=-16384&&8050+513*b<32768);
    assert(272-2.86*(b+h.n)>36&&305+.16*(b+h.n)<320);
    for(double v=floor(s.v0-2.86*b);v<=s.v1+.16*b;v+=.25){
        // Take rebound speed in [v,v+0.25], approach and later clocks together.
        if(!maxZ(0,h,v+.25))continue;
        int l=0,r=32768;
        while(l<r){
            int a=(l+r+1)/2;
            if(maxZ(a,h,v+.25))l=a;else r=a-1;
        }
        // RorySteering.costs_ok limits the sum of absolute turns.
        // Reaching |yaw|=a then returning costs at least 2a-s.yaw-l.
        int bound=ceil(256*(s.v1+1.16*b-v)+.01);
        double z=s.z,maxwest=0;
        for(int i=1;i<=b;i++){
            int a=min(s.yaw+513*i,l+513*(b-i))+15;
            a=min(a,(bound+s.yaw+l+1)/2+15);
            assert(a+16<=32768);
            double slow=max(s.v0-2.86*i,v-.16*(b-i));
            double fast=min(s.v1+.16*i,v+.25+2.86*(b-i));
            double u=cs(a+16);
            double q=i==b?(h.p-4*(b-1))*.25:1;
            double dz=q*u*(u>0?slow:fast);
            z=min(4000.,z+dz);
            if(!s.east&&i>=11)assert(z>=-1498);
            if(s.east){
                int low=7900-513*i-15,high=8050+513*i+15;
                double w=low<-16384?-1:min(sn(low&~15),sn((high+15)&~15));
                maxwest+=q*max(0.,-w)*fast;
            }
        }
        double gap=s.east?5200-maxwest-1:z-1-h.z1;
        if(gap<c.gap)c={gap,h.p,h.n,h.k,l,v};
    }
    return c;
}
double run(Start s){
    Cap c;
    int possible=0;
    for(auto r:rows){
        auto t=price(r,s);
        if(t.gap<c.gap)c=t;
        possible+=t.p>=0;
    }
    assert(possible&&c.gap>0);
    printf("yaw %d Z %.3f speeds [%.2f,%.2f] post-screen %d/%zu gap %.6f %c at q%d+n%d k%d |a|%d v%.2f\n",
           s.yaw,s.z,s.v0,s.v1,possible,rows.size(),c.gap,
           s.east?'X':'Z',c.p,c.n,c.k,c.yaw,c.v);
    return c.gap;
}
void early(Step p,int a,int b,double low,double high){
    for(int i=1;i<=11;i++){
        I dx{999,-999},dz{999,-999};
        I speed(float(low-2.86*i-.01),float(high+.16*i+.01));
        for(int yaw=(a-513*i)&~15;yaw<=b+513*i;yaw+=16){
            dx=hull(dx,speed*sn(yaw)*.25f);dz=hull(dz,speed*cs(yaw)*.25f);
        }
        auto probe=[&](int up,int radius){
            for(auto&t:ts)if(t.id&&abs(t.y)<=.01&&(a<0?t.z<0:t.x<0)&& (a<0||i<=2))
                assert(!maybe(t,p.x,p.y+float(up),p.z));
            float before=p.z.l;
            pushBox(p,up,radius);
            if(a<0)assert(p.z.l==before);
        };
        probe(60,50);probe(30,24);
        for(int j=0;j<4;j++){
            p.x=p.x+dx;p.z=p.z+dz;p.y=p.y+(1.f-i);
            probe(150,50);probe(30,50);
        }
        if(a>0&&i==2){assert(p.x.l>2580);p.show();puts("");break;}
        printf("early %2d ",i);p.show();puts("");
    }
}
}
int main(int argc,char**argv){
    setup();first1541();
    if(argc>1)verify(argv[1]);
    Step s{{1470-36,1477-21},{-1943,-1942},{-2789+55,-2783+75}};
    pushBox(s,30,24);pushBox(s,60,50);
    printf("new release ");s.show();puts("");
    using namespace sweep1541;
    geometry();directions();bands();walls();
    fflush(stdout);
    early(s,-4708,-3684,272,304);
    early({west.x,west.y,west.z},-4522,-3937,303,305);
    early({east.x,east.y,east.z},7900,8050,303,305);
    assert(run({4708,s.z.l,272,304})>9);
    assert(run({4522,-2742,303,305})>240);
    assert(run({8050,-2732,303,305,true})>360);
}
