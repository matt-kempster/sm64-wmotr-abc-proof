// Can the first slide catch 894 and 1050 together when landing farther down?
// Supplied landings and relative stick directions only. See pin_shift_pair.md.
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
#include "first_slide.h"

struct Input {
    float speed, side;
    int yaw, turn; // yaw on touchdown and angle relative to the old slide yaw
    float mag=1;
    Motion slide() const {
        if(!side)return slide303({0,0,0,speed,yaw,1220},turn,mag);
        float x=speed*sn(yaw)+side*sn(yaw+16384);
        float z=speed*cs(yaw)+side*cs(yaw+16384);
        float old=sqrtf(x*x+z*z),f=cs(turn);
        if(f<0)f*=.5f+.5f*speed/100.f;
        float loss=.98f+mag*f*.02f;
        x+=z*mag*sn(turn)*.05f;
        z-=x*mag*sn(turn)*.05f;
        float b=sqrtf(x*x+z*z);
        x=x*old/b*loss;
        z=(z*old/b+10.f*ts[1220].z)*loss;
        int delta=s16(angle(z,x)-yaw);
        assert(abs(delta)<16384);
        return {x,z,sqrtf(x*x+z*z),s16(yaw+clamp(delta,-512,512))};
    }
};

// Dry airborne butt slide, full stick, no bounce. Stop at the first
// landing, bonk, timer transfer, unresolved ceiling or missing floor.
struct Tail {
    M m{};
    float vy=0;
    int reached=0,stop=0;
    bool next(int turn,int n) {
        auto &[x,y,z,s,a,f]=m;
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        float h;
        f=floorAt(x,y,z,h);
        if(!f || (n>30 && y-h>500.f)){stop=-1;return false;}
        s-=.35f;s+=1.5f*cs(turn);if(s>32)s-=1.f;
        a=s16(int(a+512.f*sn(turn)));
        int bonk=0;
        for(int q=1;q<=4;q++){
            x+=.25f*(s*sn(a));z+=.25f*(s*cs(a));y+=.25f*vy;
            int u=wall(x,y+150,z,50,q),l=wall(x,y+30,z,50,q);
            f=floorAt(x,y,z,h);
            if(!f||max(h,y)+160.f>=ceiling(x,z,h)){stop=-2;return false;}
            if(y<=h){stop=f;return false;}
            int w=u?u:l;
            if(w&&abs(int(s16(ts[w].ang-a)))>24576)bonk=w;
        }
        if(bonk){stop=-bonk;return false;}
        vy=max(-75.f,vy-4.f);
        reached=n;
        return true;
    }
};

struct Shift {
    M input;
    Input a;
    Motion v;
    Exit e;
    Contacts c;
    int r;
    Tail follow;
    void show()const{
        printf("r%d q%d start",r,e.q);input.print();
        printf(" side %.10g turn %d mag %.9g vx %.10g vz %.10g hits %s",a.side,a.turn,a.mag,v.vx,v.vz,c.list(true).c_str());
        if(e.q){
            printf(" exit");e.end.print();
            printf(" air %d stop %d",follow.reached,follow.stop);
            follow.m.print();
        }
        puts("");
    }
};
bool test(float x,float z,Input a,Motion v,Shift &out){
    Entry p{};
    float h;
    int f=floorAt(x,-1942,z,h);
    if((f!=1220&&f!=1541)||!startPoint(f,x,z,p)||!p.airClear||p.prior.size)return false;
    p.input.s=a.speed;p.input.a=a.yaw;
    Exit e{};
    Contacts c;
    roll(p,v,c,e);
    int r=0;
    for(int j=1;j<c.size;j++){
        auto b=c.hits[j-1],d=c.hits[j];
        if(b.q==1&&d.q==1&&b.r==d.r&&b.id==894&&d.id==1050){r=b.r;break;}
    }
    if(!r)return false;
    Tail t{e.end};
    if(e.q)for(int n=1;n<=40;n++)if(!t.next(n<=28?15488:11520,n))break;
    out={p.input,a,v,e,c,r,t};
    return true;
}
void report(float x,float z,Input a) {
    Motion m=a.slide();
    float y;
    int f=floorAt(x,-1940,z,y);
    auto bits=[](float r){uint32_t n;memcpy(&n,&r,4);return n;};
    printf("v %.12g %u %.12g %u s %.12g %u yaw %d\n",m.vx,bits(m.vx),m.vz,bits(m.vz),m.s,bits(m.s),m.yaw);
    for(int q=1;q<=4;q++){
        printf("start %d x %.12g %u y %.12g %u z %.12g %u f %d",q,x,bits(x),y,bits(y),z,bits(z),f);
        x+=ts[f].y*(m.vx*.25f);z+=ts[f].y*(m.vz*.25f);
        printf(" pre %.10g %u %.10g %u",x,bits(x),z,bits(z));
        wall(x,y+30,z,24,q);
        printf(" lo %.10g %u %.10g %u",x,bits(x),z,bits(z));
        wall(x,y+60,z,50,q);
        float h;
        f=floorAt(x,y,z,h);
        printf(" hi %.10g %u %.10g %u\n",x,bits(x),z,bits(z));
        if(!f||y>h+100)break;
        y=h;
    }
}
Shift witness(float x,float z,Input a,int r,int q) {
    Shift b{};
    assert(test(x,z,a,a.slide(),b)&&b.r==r&&b.e.q==q);
    b.show();
    return b;
}
void screen(float speed,float side,int yaw){
    int count=0,paired[2]={},ext[2][5]={},air[2][5]={};
    for(int ix=0;ix<=32;ix++)for(int iz=0;iz<40;iz++){
        float x=1456.25f+ix,z=-2809.875f+iz;
        for(int d=-32768;d<32768;d+=512) {
            Input a{speed,side,yaw,d};
            Shift b{};
            count++;
            if(!test(x,z,a,a.slide(),b))continue;
            int k=b.r==50;
            paired[k]++;
            ext[k][b.e.q]++;
            if(b.e.q&&b.follow.reached)air[k][b.e.q]++;
        }
    }
    printf("survey %.8g %.8g %d starts %d",speed,side,yaw,count);
    for(int k:{0,1}){
        printf(" r%d paired %d",k?50:24,paired[k]);
        for(int i=2;i<=4;i++)printf(" q%d %d/%d",i,air[k][i],ext[k][i]);
    }
    puts("");
}
// Move the landing alone. Use eighth-unit grid points strictly
// inside the road. Measure both clearance of the lip and the first
// full airborne update, keeping the same first stick throughout.
void patch(Input a){
    Motion m=a.slide();
    int loX=INT_MAX,loZ=INT_MAX,hiX=INT_MIN,hiZ=INT_MIN;
    int pairs=0,launches=0,air=0;
    for(int i=1;i<=256;i++)for(int j=1;j<=256;j++){
        float x=1456+i/8.f,z=-2810+j/8.f;
        Shift b{};
        if(!test(x,z,a,m,b)||b.r!=24)continue;
        pairs++;
        if(!b.e.q)continue;
        launches++;
        if(!b.follow.reached)continue;
        air++;
        loX=min(loX,i);hiX=max(hiX,i);
        loZ=min(loZ,j);hiZ=max(hiZ,j);
    }
    assert(air>0);
    printf("grid %.8g yaw %d of 65536 pairs %d launches %d air %d extent %.3f..%.3f %.3f..%.3f rectangle %d\n",
        a.speed,a.yaw,pairs,launches,air,1456+loX/8.,1456+hiX/8.,-2810+loZ/8.,-2810+hiZ/8.,(hiX-loX+1)*(hiZ-loZ+1));
}
int main(){
    init();indexCeilings();
    patch({30.57f,10,-19712,0});
    patch({36,10,-24368,0,0});
    patch({130,10,-24368,8192});
    report(1462.25,-2806,{36,10,-24368,0,0});
    report(1460,-2808,{130,10,-24368,8192});
    report(1462.25,-2809.875,{30.57f,10,-19712,0});
    witness(1464,-2786,{301.62854f,10,-24368,8192},50,2);
    witness(1462.25,-2806,{36,10,-24368,0,0},24,4);
    witness(1460,-2808,{130,10,-24368,8192},24,2);
    witness(1462.25,-2806,{100,0,-18000,0},24,2);
    witness(1460,-2808,{54.159671783447266f,0,-19000,4096},24,3);
    witness(1462.25,-2806,{54.159671783447266f,10,-24368,8192},24,4);
    witness(1460,-2808,{54.159671783447266f,1.45500767f,-28708,0},24,0);
    for(int i=3000;i<=3060;i++){
        Input a{i/100.f,10,-19712,0};
        Shift b{};
        if(test(1462.25,-2809.875,a,a.slide(),b)&&b.e.q==4){
            b.show();
            break;
        }
    }
    witness(1462.25,-2809.875,{30.6f,10,-19712,0},24,4);
    screen(54.159671783447266f,1.45500767f,-28708);
    screen(54.159671783447266f,10,-28708);
    screen(54.159671783447266f,10,-24368);
    screen(36,10,-24368);
    screen(100,0,-18000);
    screen(130,10,-24368);
    screen(301.62854f,10,-24368);
}
