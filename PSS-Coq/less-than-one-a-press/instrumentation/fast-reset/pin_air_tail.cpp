// Airborne follow-up for a freefall landing near Rory's pin.
// Coordinates are supplied, directions relative to stored slide yaw
// on the first update, and relative to facing in the air.
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

using namespace std;
constexpr float approach=301.6285400390625f;

struct Launch {
    M m;
    Contacts contacts;
    int rel,q;
    float mag;
};

// Full magnitude landing and slide stick, normalized sideways velocity
// from update_air_without_turn. Positive 10 is maximum to Mario's right.
bool land(float x,float z,float speed,float side,int d,Launch& out) {
    Entry e{};
    float h;
    if(!startPoint(floorAt(x,-1942,z,h),x,z,e))return false;
    int a=-24368;
    e.input.s=speed;e.input.a=a;
    float origX=speed*sn(a)+side*sn(a+16384),origZ=speed*cs(a)+side*cs(a+16384);
    float old=sqrtf(origX*origX+origZ*origZ);

    float f=cs(d);if(f<0)f*=.5f+.5f*speed/100.f;
    float loss=.98f+f*.02f;
    float vx=origX+origZ*sn(d)*.05f,vz=origZ-vx*sn(d)*.05f;
    float b=sqrtf(vx*vx+vz*vz);
    vx=vx*old/b*loss;
    vz=(vz*old/b-10.f*fabsf(ts[1220].z))*loss;
    int yaw=a+clamp(int(s16(angle(vz,vx)-a)),-512,512);
    Motion m{vx,vz,sqrtf(vx*vx+vz*vz),yaw};
    Exit r; Contacts c;
    if(!roll(e,m,c,r))return false;
    out={r.end,c,d,r.q,1};
    return true;
}
struct Air{
    M m;float vy=0;
    float gap=0;
    int t=0,bounce=0;
    int test(int dir){
        auto &[x,y,z,s,a,f]=m;
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        float h;
        f=floorAt(x,y,z,h);
        if(!f)return -1;
        gap=y-h;
        if(++t>30 && gap>500.f)return 3;
        s-=.35f;s+=1.5f*cs(dir);s-=1.f;
        a=s16(int(a+512.f*sn(dir)));
        bool bonk=false;
        for(int q=1;q<=4;q++) {
            x+=.25f*(s*sn(a));
            z+=.25f*(s*cs(a));
            y+=.25f*vy;
            int u=wall(x,y+150,z,50,q),l=wall(x,y+30,z,50,q);
            f=floorAt(x,y,z,h);
            if(!f||max(y,h)+160.f>=ceiling(x,z,h))return -2;
            int w=u?u:l;
            if(y<=h) {
                y=h;
                gap=0;
                vy=max(-75.f,vy-4.f);
                if(bounce||vy>=0||ts[f].y<.9848077f)return -3;
                vy*=-.5f;bounce=t;
                return 2;
            }
            if(w&&abs(int(s16(ts[w].ang-a)))>24576)bonk=true;
        }
        vy=max(-75.f,vy-4.f);
        gap=y-h;
        return bonk?-4:1;
    }
};

// Reproduce the nearest full-stick table bin for a given camera yaw.
// A fixed yaw in the experiment is a sensitivity test, not a camera model.
array<int,65536> nearest;
void sticks(){
    set<int> offsets;
    auto raw=[](int a){return a<=-8?a+6:a>=8?a-6:0;};
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        float x=raw(i),y=raw(j),m=sqrtf(x*x+y*y);
        if(m<64)continue;
        x*=64.f/m;y*=64.f/m;
        int a=uint16_t(angle(-y,x));
        offsets.insert(a);offsets.insert(a+65536);offsets.insert(a-65536);
    }
    for(int i=0;i<65536;i++){
        auto it=offsets.lower_bound(i);
        nearest[i]=*it-i<i-*prev(it)?*it:*prev(it);
    }
}
constexpr int ideal=65536;
int aim(int bin,int ref,int camera){
    if(camera==ideal)return bin;
    return s16(camera+nearest[uint16_t(ref+bin+8-camera)]-ref);
}
struct Plan{int slide,first,cut,second,third,last;};
constexpr Plan example{8192,15488,28,11520,7680,3072};
float boxGap(M p){return hypotf(p.x+6385,p.z-5770);}
void show(M m,float gap,float vy,int t){
    printf("t %d",t);m.print();printf(" gap %.7f vy %.3f\n",gap,vy);
}

// Freefall has no facing change. Reject all walls, landings or ceilings.
bool freefall(Air &air,int dir,int camera,bool verbose){
    auto &[x,y,z,s,a,f]=air.m;
    float &vy=air.vy;
    for(int t=57;t<=65;t++){
        if(wall(x,y+60,z,50,0)||wall(x,y+30,z,24,0))return false;
        float h;
        if(!floorAt(x,y,z,h)||y<=h)return false;
        int d=aim(dir,a,camera);
        s-=.35f;s+=1.5f*cs(d);s-=1.f;
        float side=10*sn(d);
        float dx=.25f*(s*sn(a)+side*sn(a+16384));
        float dz=.25f*(s*cs(a)+side*cs(a+16384));
        for(int q=1;q<=4;q++){
            x+=dx;z+=dz;y+=vy*.25f;
            if(wall(x,y+150,z,50,q)||wall(x,y+30,z,50,q))return false;
            f=floorAt(x,y,z,h);
            if(!f||y<=h||y+160.f>=ceiling(x,z,h))return false;
        }
        vy=max(-75.f,vy-4.f);
        if(verbose)show(air.m,y-h,vy,t);
    }
    return true;
}
int overlap(M m){
    float h;
    if(!floorAt(m.x,m.y,m.z,h)||boxGap(m)>=117.f)return -1;
    float roof=ceiling(m.x,m.z,h);
    for(int i=0;i<10;i++){
        float next=m.y+20-2*i;
        if(next+160.f<roof)m.y=next;
        if(m.y+160.f>=-4210.f&&m.y<=-4150.f)return i+1;
    }
    return -1;
}
int line(Plan p,int camera,float x,float z,float speed,float side,bool verbose=false){
    Launch launch;
    if(!land(x,z,speed,side,aim(p.slide,-24368,camera),launch))return 0;
    Air r{launch.m};
    if(verbose) {
        printf("launch quarter %d %s",launch.q,launch.contacts.list(true).c_str());
        launch.m.print();puts("");
    }
    for(int t=1;t<=57;t++){
        int d=t<=p.cut?p.first:t<=40?p.second:p.third;
        int outcome=r.test(aim(d,r.m.a,camera));
        if(t==57){
            if(outcome!=3||!live(r.m.f))return 2;
            break;
        }
        if(t==40){
            if(outcome!=2||r.m.f!=1585)return 1;
        }else if(outcome!=1)return (t<40?1:2);
        if(verbose)show(r.m,r.gap,r.vy,t);
    }
    if(!freefall(r,p.last,camera,verbose))return 3;
    int hit=overlap(r.m);
    if(verbose)printf("box distance %.8f first overlap at rise %d\n",boxGap(r.m),hit);
    return hit>0?5:4;
}
void controls(){
    // Probe two families of incoming lateral velocities. Indicator only.
    for(int offset:{0,4})for(int side:{0,10}){
        int trials=0,launches=0,rebounds=0,clears=0,hits=0;
        for(int d=4096;d<=18432;d+=128)for(int cut=26;cut<=32;cut++)
        for(int a=15040;a<=16000;a+=128)for(int b=9472;b<=13312;b+=512){
            int k=line({d,a,cut,b,7680,3072},ideal,1460+offset,-2782-offset,approach,side);
            trials++;launches+=k>=1;rebounds+=k>=2;clears+=k>=3;hits+=k==5;
        }
        printf("offset %d side %d trials %d launched %d bounced %d cleared %d overlap %d\n",
               offset,side,trials,launches,rebounds,clears,hits);
    }
}
// Hold every subsequent target fixed and sample a square in the road.
// The finer pass resolves a shift in X that is below a quarter unit.
void nearestShift(int den){
    int success=0, tries=0;
    float d=1e9f,u=0,v=0;
    for(int i=0;i<=4*den;i++)for(int j=0;j<=4*den;j++){
        float x=1460+i/float(den),z=-2782-j/float(den);
        int k=line(example,ideal,x,z,approach,10);
        tries++;
        if(k==5){
            success++;float a=hypotf(x-1460,z+2782);
            if(a<d)d=a,u=x,v=z;
        }
    }
    printf("nearest den %d tries %d success %d x %.9g z %.9g dist %.9g\n",den,tries,success,u,v,d);
    if(success)line(example,ideal,u,v,approach,10,true);
}
void coupled() {
    int success=0;float best=1e9f,bx=0,bz=0,bs=0;
    int bd=0,ba=0;
    // Each terminal side choice has some input speed. Check only the suffix.
    for(int a=0;a<=16384;a+=64){
        float side=10*sn(a);
        for(int d=4096;d<=12800;d+=64){
            Plan p=example;p.slide=d;
            if(line(p,ideal,1464,-2786,approach,side)!=5)continue;
            success++;
            for(int i=0;i<=64;i++)for(int j=0;j<=64;j++){
                float x=1460.f+i/16.f,z=-2782.f-j/16.f;
                float r=hypotf(x-1460,z+2782);
                if(r>=best)continue;
                if(line(p,ideal,x,z,approach,side)==5)
                    best=r,bx=x,bz=z,bs=side,bd=d,ba=a;
            }
        }
    }
    printf("coupled %d d %d x %.9g z %.9g dist %.9g side %.9g from %d\n",success,bd,bx,bz,best,bs,ba);
}
// Broaden the approach to the rebound at exact B. Vary three turns
// before the rebound. Keep the original +7680 after it, and measure
// clearance at +56. This is a sampled search, not an upper bound.
void threeTurns(){
    std::mt19937 rng(1983);
    for(int side:{10,0}){
        int launches=0,bounces=0,hits=0;
        float best=-1e5;
        for(int t=0;t<180000;t++){
            int slide=16*(rng()%1025);
            int firstEnd=1+rng()%11, first=13056+16*(rng()%385);
            int secondEnd=21+rng()%15, second=13056+16*(rng()%353);
            int last=7808+16*(rng()%673);
            Launch a;
            if(!land(1460,-2782,approach,side,slide,a))continue;
            Air r{a.m};
            launches++;
            int i;
            for(i=1;i<=40;i++){
                int h=r.test(i<=firstEnd?first:i<=secondEnd?second:last);
                if(h!=(i==40?2:1))break;
            }
            if(i!=41||r.m.f!=1585)continue;
            bounces++;
            for(i=41;i<=56;i++)if(r.test(7680)!=1)break;
            if(i!=57)continue;
            hits+=r.gap>500;
            best=max(best,r.gap);
        }
        printf("three turns side %d launches %d bounces %d hits %d max gap %.8f\n",
               side,launches,bounces,hits,best);
    }
}
#ifndef PSS_PIN_AIR_TAIL_LIBRARY
int main(){
    init();indexCeilings();sticks();
    if(line(example,ideal,1464,-2786,approach,10,true)!=5)return 1;
    int counts[6]{};
    for(int yaw=0;yaw<65536;yaw++)
        counts[line(example,yaw,1464,-2786,approach,10)]++;
    printf("fixed-camera stops, then successes:");
    for(int c:counts)printf(" %d",c);
    puts("");
    controls();
    nearestShift(128);
    coupled();
    threeTurns();
    return 0;
}
#endif
