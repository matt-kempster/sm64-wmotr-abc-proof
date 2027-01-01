// A later cut through the pillar using relative and projected raw controls.
// Starts from the fixed 1033 patch in the static model, as in t11-clock.cpp.
#define CLOCK_LIBRARY
#include "t11-clock.cpp"
// A second calculation can reuse the two turn arrays via QUARTER85_LIBRARY.
namespace bridge {
using namespace clocktest;
struct Choices{int g;Turns d;};
const Choices programs[]={
    {3364,{0,-2541,-1137,52,1413,2630,3992,5171,5788,6715,7411,7847,8796,9143,9529,10564,10261,10260,10807,11018,11124,11603,10378,-4492,-2023,1123,4890,8632,11077,11691,12276,12484,11960,11944,11755,12261,11606,10760,10966,9832,9398,8902,7015,5177,5368,4426,5590,3591,4310,4644,3419,-55,885,1194,-436,1316,1336,1004,1356,3122,}},
    {3157,{0,-2442,-1062,-45,1511,2844,4340,5004,5579,6565,7603,8286,8741,9384,9307,9780,10100,10422,10503,10697,11302,11333,11076,-4100,-2285,355,5402,8858,11000,11946,12628,12245,12298,11704,11211,11659,11428,10922,10149,10598,9514,8678,7670,7240,5162,4475,5000,3752,4313,2886,3546,1337,1315,1256,299,1706,-19,540,531,3122,}},
};
struct Result{
    Run r;
    double cost;
};
bool test58(float s,Choices c,int i,int j,const Turns *raw,Result& out,bool detail=false){
    auto q=middle::cell(s);
    q.x+=i/16384.f;q.z+=j/2048.f;
    auto& r=out.r;
    Costs meter{};meter.detail=detail;
    if(!exitAt(q,slide303(q,c.g,1),r.m))return false;
    if(detail){printf("start");q.print();printf(" ground turn %d takeoff",c.g);r.m.print();puts("");}
    for(int k=1;k<=58;k++){
        int d=raw?s16((*raw)[k]+flight::ref[k-1].camera-r.m.a):c.d[k];
        if(k==22){
            auto [x,y,z,v,a,f]=r.m;
            v-=.35f;v+=1.5f*cs(d);v-=1;
            a=s16(int(a+512.f*sn(d)));
            float dx=.25f*(v*sn(a)),dz=.25f*(v*cs(a));
            x+=dx;z+=dz;
            if(x<=-4588||x>=-4565||z>=-3251||z<=-3270||z+dz<=-3201||
               266.*(x+dx+4588.)-154.*(z+dz+3251.)>=-15300)return false;
            if(detail)printf("quarter 85 %.8f %.8f %.8f yaw %d speed %.8f quarter 86 %.8f %.8f\n",x,y+.25f*r.vy,z,a,v,x+dx,z+dz);
        }
        auto before=meter.total;
        if(!r.step(k,d,meter)||meter.total>116||(k>34&&meter.total!=before))return false;
        if(k==22&&meter.total)return false;
        if(k==34&&(r.b!=34||r.quarter!=1||r.bounce.f!=1417))return false;
        if(k==51&&(r.ff!=51||!live(r.atFreefall)))return false;
        if(detail&&(k==22||k==34||k==49||k==50||k==51||k==58)){
            float h;int f=floorAt(r.m.x,r.m.y,r.m.z,h);assert(f);
            printf("air %d",k);r.m.print();printf(" gap %.7f cost %.8f\n",r.m.y-h,meter.total);
        }
        if(r.m.z>=5653)return false;
    }
    out.cost=meter.total;
    return true;
}
// A neutral stick in freefall removes both analog acceleration and
// sideways motion. Compare with update_air_without_turn in the game.
bool neutral(Run r,double& radius,bool detail=false){
    auto& [x,y,z,s,a,f]=r.m;
    assert(r.ff==51&&s>220);
    if(wall(x,y+60,z,50,0)||wall(x,y+30,z,24,0))return false;
    float h;f=floorAt(x,y,z,h);
    if(!f||y<=h||y+160>=ceiling(x,z,h))return false;
    s-=.35f;s-=1.f;
    float dx=.25f*(s*sn(a)),dz=.25f*(s*cs(a));
    for(int i=1;i<=4;i++){
        x+=dx;z+=dz;y+=.25f*r.vy;
        if(wall(x,y+150,z,50,i)||wall(x,y+30,z,50,i))return false;
        f=floorAt(x,y,z,h);
        if(!f||y<=h||y+160>=ceiling(x,z,h))return false;
    }
    radius=hypot(x+6385.,z-5770.);
    if(detail){printf("neutral 59");r.m.print();printf(" radius %.9f\n",radius);}
    return hit(r,true);
}
struct Count{int hits=0,first=-1,pairs=0;double worst=0;};
Count last(const Run& r){
    Count c;bool good[4096]{};
    for(int i=0;i<4096;i++){
        Costs m{};auto t=r;
        if(!t.step(59,i*16,m)||m.total||!hit(t,true))continue;
        if(!c.hits)c.first=i;
        c.worst=max(c.worst,hypot(t.m.x+6385.,t.m.z-5770.));
        good[i]=true;c.hits++;
    }
    for(int cam=-32768;cam<=32767;cam++){
        bool hit=false;
        for(int y:{127,-127}){
            int a=angle(-float(raw(y)),0);
            int d=uint16_t(a+cam-r.m.a);
            hit|=good[d>>4];
        }
        if(hit)c.pairs++;
    }
    return c;
}
void check(int n,float speed,bool scan){
    auto c=programs[n];
    printf("program %d speed %.15f\n",n,speed);
    Turns raw{};
    auto q=middle::cell(speed);q.x-=256/16384.f;q.z+=64/2048.f;
    Run r;
    assert(exitAt(q,slide303(q,c.g,1),r.m));
    for(int i=0;i<=58;i++){
        int yaw=i?r.m.a:stored,cam=i?flight::ref[i-1].camera:landingCamera,d=i?c.d[i]:c.g;
        raw[i]=s16(yaw+d-cam);
        auto [x,y]=pad.at(raw[i]);
        assert(stick(i,d,yaw,cam)==d);
        if(i)assert(r.step(i,d));
    }
    Result actual{};
    assert(test58(speed,c,-256,64,&raw,actual,true));
    Count count=last(actual.r);
    printf("verified %d last bins first %d worst radius %.8f\n",count.hits,count.first,count.worst);
    assert(count.hits>0);
    double radius=0;
    auto yes=neutral(actual.r,radius,true);
    printf("neutral %d up/down cameras %d\n",yes,count.pairs);
    if(!scan)return;
    for(const Turns *mode:{(const Turns*)nullptr,(const Turns*)&raw}){
        float low=INFINITY,all=INFINITY,center=INFINITY,pair=INFINITY;
        int n=0,survive=0;Count b;
        for(float v=259.89111328125f;v<=speed;v=nextafterf(v,INFINITY)){
            n++;Result u{};
            if(!test58(v,c,-256,64,mode,u))continue;
            survive++;
            auto d=last(u.r);
            if(!isfinite(center)&&neutral(u.r,radius))center=v;
            if(!d.hits)continue;
            if(!isfinite(low))low=v,b=d;
            if(!isfinite(pair)&&d.pairs==65536)pair=v;
            if(d.hits==4096){all=v;break;}
        }
        printf("raw %d comparisons %d survive %d first %.15f count %d robust %.15f\n",!!mode,n,survive,low,b.hits,all);
        printf("neutral first %.15f up/down first %.15f\n",center,pair);
        assert(low==center&&center==pair);
        Result u{};
        assert(test58(center,c,-256,64,mode,u,!!mode));
        assert(neutral(u.r,radius,true));
        assert(b.pairs==65536&&b.hits);
        printf("first neutral full-stick hits %d up/down cameras %d\n",b.hits,b.pairs);
    }
}
}
#ifndef QUARTER85_LIBRARY
int main(int argc,char** argv){
    assert(argc>=2);init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    bridge::check(0,268.41f,argc>2);
    bridge::check(1,268.25f,argc>2);
}
#endif
