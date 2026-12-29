// First slide formula at the archived floor-1244 approach. The archived
// action is deceleration. Grant the change at the start of the next step.
#ifdef NDEBUG
#error This calculator needs assertions enabled
#endif
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
namespace local1244 {
static unsigned bits(float f){unsigned b;memcpy(&b,&f,4);return b;}
constexpr float speed=277.783844f;
float norm(float vx,float vz){return sqrtf(vx*vx+vz*vz);}
float loss(float mag,int d){
    float f=cs(d);
    if(f<0)f*=.5f+.5f*speed/100.f;
    return mag*f*.02f+.98f;
}
Motion slide(int yaw,int d,float mag) {
    float vx=sn(yaw)*speed,vz=cs(yaw)*speed;
    float speed0=norm(vx,vz),friction=loss(mag,d);
    vx+=vz*mag*sn(d)*.05f;
    vz-=vx*mag*sn(d)*.05f;
    float n=norm(vx,vz);
    vx=vx*speed0/n;
    vz=vz*speed0/n;
    auto& t=ts[1244];
    float a=10.f*norm(t.x,t.z);
    vx=(vx+a*sn(t.ang))*friction;
    vz=(vz+a*cs(t.ang))*friction;
    int heading=angle(vz,vx);
    int diff=s16(yaw-heading);
    assert(abs(diff)<16384);
    return {vx,vz,norm(vx,vz),s16(yaw-clamp(diff,-512,512))};
}
struct Peak{
    Motion best{};
    int h=0,d=0,n=0;float m=0;
    void note(Motion v,int h0,int d0,float m0){
        if(v.s>best.s){best=v;h=h0;d=d0;m=m0;n=0;}
        if(v.s==best.s)n++;
    }
    void show(){
        float x=sn(h)*speed,z=cs(h)*speed;
        printf("h %d x %.12g %u z %.12g %u norm %.12g\n",h,x,bits(x),z,bits(z),norm(x,z));
        printf("max %.12g %u d %d mag %.9g count %d vx %.12g (%u) vz %.12g (%u) face %d slide %d\n",
          best.s,bits(best.s),d,m,n,best.vx,bits(best.vx),best.vz,bits(best.vz),best.yaw,angle(best.vz,best.vx));
    }
};
constexpr int cam=-31471,sy=-4492,face=1310;
int dead(int a){return a<=-8?a+6:a>=8?a-6:0;}
void pads(){
    Peak best;
    map<int,pair<int,int>> example;
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        float a=dead(i),b=dead(j),r=norm(a,b);
        if(r>64){
            a*=64/r;b*=64/r;r=64;
        }
        float m=r/64*(r/64);
        int d=s16((r>0?angle(-b,a)+cam:face)-sy);
        Motion v=slide(face,d,m);
        if(m==1)example.emplace(s16(d&~15),make_pair(i,j));
        best.note(v,face,d,m);
        if((i==46&&j==71)||(i==47&&j==73)||(i==48&&j==75)||(i==50&&j==78))
            printf("raw (%d,%d) d %d m %.9g speed %.12g\n",i,j,d,m,v.s);
    }
    best.show();
    assert(bits(best.best.s)==1133040435u&&best.n==52);
    assert(example.count(-112)&&example.count(0));
    for(int d:{-112,-16,0,16})if(example.count(d))
        printf("example d bin %d raw %d,%d\n",d,example[d].first,example[d].second);
}
void run(){
    init();indexCeilings();
    set<float> mags;
    for(int x=-128;x<128;x++)for(int z=-128;z<128;z++){
        float m=min(64.f,norm(dead(x),dead(z)))/64.f;
        mags.insert(m*m);
        mags.insert(m*m/4.f);
    }
    auto&t=ts[1244];printf("normal %u %u %u angle %d speed %u gain %u mags %zu\n",bits(t.x),bits(t.y),bits(t.z),t.ang,bits(speed),bits(10.f*t.z),mags.size());
    assert(t.ang==-32768&&t.x==0.f&&bits(t.z)==3201651652u&&bits(10.f*t.z)==3229963354u);
    assert(mags.size()==2017&&bits(speed)==1133175893u);
    assert(bits(speed*sn(face))==1107932369u&&bits(speed*cs(face))==1133105719u);
    pads();
    Entry p{};assert(startPoint(1244,2132.71923828125f,680.69439697265625f,p));
    printf("y %.12g\n",p.input.y);
    for(int h:{1310,-32768}){
        Peak p;
        for(float m:mags)for(int d=-32768;d<32768;d+=16)p.note(slide(h,d,m),h,d,m);
        assert(bits(p.best.s)==(h==face?1133040435u:1133312422u));
        p.show();printf("full bins");
        for(int d=-32768;d<32768;d+=16)if(slide(h,d,1).s==p.best.s)printf(" %d",d);
        puts("");
    }
    // Any incoming heading, same speed. A strict upper bound for
    // all submaximal magnitudes permits discarding them en masse.
    Peak global;
    float oldmax=0,less=*next(mags.rbegin()),fr=loss(less,0);
    for(int a=-32768;a<32768;a+=16){
        oldmax=max(oldmax,norm(sn(a)*speed,cs(a)*speed));
        assert(cs(a)<=1&&cs(a)>=-1&&sn(a)>=-1&&sn(a)<=1);
        for(int d=-32768;d<32768;d+=16)
            global.note(slide(a,d,1),a,d,1);
    }
    printf("all headings oldmax %.12g second magnitude %.12g factor %.12g\n",oldmax,less,fr);
    global.show();
    assert(bits(global.best.s)==1133312422u&&oldmax<277.78388&&fr<.999986);
    // Binary32 error allowance and submaximal-angle cutoff, see notes.
    constexpr double u=0x1p-24;
    const double upper=(277.78388*pow((1+u)/(1-u),2)+4.16655)*pow(1+u,4);
    assert(upper<281.951&&281.951*.999986<global.best.s);
    // Supplied headings in the downhill-facing half circle, sampled at
    // the 4096 trigonometric bins. The +16384 bin admits e.g. +16385.
    Peak air;
    Exit best{};
    int lo=65536,hi=0;
    long long count=0;
    for(int a=16384;a<49152;a+=16)for(int d=-32768;d<32768;d+=16){
        auto v=slide(a==16384?a+1:a,d,1);
        Exit r{};Contacts c{};
        if(!roll(p,v,c,r))continue;
        count++;
        if(v.s>air.best.s)best=r;
        air.note(v,a,d,1);
        lo=min(lo,a);hi=max(hi,a);
    }
    printf("full downhill air %lld incoming bins %d...%d\n",count,lo,hi);
    if(count){
        air.show();
        printf("best q %d last %d",best.q,best.edge);
        best.end.print();puts("");
    }
    // Now test every magnitude that can tie or improve this full-stick
    // maximum. Include all four quarters and both wall query radii.
    Peak all;
    long long tried=0,rolled=0;
    assert(air.best.s>281.951*.9974);
    for(float m:mags)for(int d=-32768;d<32768;d+=16){
        if(loss(m,d)<.9974)continue;
        for(int a=16384;a<49152;a+=16){
            ++tried;
            auto v=slide(a==16384?a+1:a,d,m);
            if(v.s<air.best.s)continue;
            ++rolled;
            Exit r{};Contacts c{};
            if(roll(p,v,c,r))all.note(v,a,d,m);
        }
    }
    printf("all magnitudes %lld velocity tests %lld geometry tests\n",tried,rolled);
    all.show();
    assert(all.best.s==air.best.s&&bits(all.best.s)==1133288628u);
    assert(all.h==26480&&all.d==-112&&all.m==1&&all.n==1);
    assert(best.q==4&&best.edge==1244&&best.end.f==1652);
    for(int h:{face,-32768}){
        int n=0;
        for(float m:mags)for(int d=-32768;d<32768;d+=16){
            Exit r{};Contacts c{};
            n+=roll(p,slide(h,d,m),c,r);
        }
        assert(n==0);
        printf("h %d departures %d\n",h,n);
    }
}
}
int main(){local1244::run();}
