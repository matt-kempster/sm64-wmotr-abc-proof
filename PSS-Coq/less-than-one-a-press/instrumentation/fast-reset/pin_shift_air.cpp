// Counterfactual arch landings. File pin_arch_jp.py documents the JP prefix.
// Only the entering sample is measured. No game replay is performed here.
#include "../late-1042/search/motion.h"
constexpr int yaw=-28708,cam=4051;
constexpr float goalX=1462.2501220703125f,goalZ=-2784.9384765625f;
struct Pad{
    int i,j;
    float push,side;
    Pad(int x,int y):i(x),j(y){
        auto mod=[](int t)->float{return t<=-8?t+6:t>=8?t-6:0;};
        float u=mod(x),v=mod(y),mag=sqrtf(u*u+v*v);
        if(mag>64){u*=64.f/mag;v*=64.f/mag;mag=64;}
        float m=(mag/64)*(mag/64);
        int a=angle(-v,u)+cam-yaw;
        push=m*cs(a)*1.5f;side=m*sn(a)*10;
    }
};
using Path=array<Pad,5>;
const Path original={Pad(32,28),Pad(52,20),Pad(32,26),Pad(44,14),Pad(-16,65)};
struct Check {
    int previous=0,quarter=0,radius=0,pair=0;
    bool loud;
    void touch(int q,float r,int t,float x,float z,float h){
        if(loud)printf(" wall %d at h %.9g r%g x %.9g z %.9g\n",t,h,r,x,z);
        if(q==1&&quarter==q&&r==radius&&previous==894&&t==1050)pair=r;
        quarter=q;radius=r;previous=t;
    }
};
// No ceiling triangle has any projection in the region checked here.
// Test the mesh once, then reject trajectories leaving the region.
bool region(float x,float z){return x>=1350&&x<=1610&&z>=-2900&&z<=-2510;}
void checkRegion(){
    for(auto &t:ts)if(t.id&&t.y<-.01f){
        int x0=8192,x1=-8192,z0=8192,z1=-8192;
        for(auto p:t.v){
            x0=min(x0,p.x);x1=max(x1,p.x);
            z0=min(z0,p.z);z1=max(z1,p.z);
        }
        assert(x1<1350||x0>1610||z1< -2900||z0> -2510);
    }
}
struct Arch {
    float x=1545.6351318359375f,y=-1682,z=-2547.88134765625f;
    float v=58.744014739990234f,vx=0,vz=0,vy=-52;
    int floor=0;
    bool body(){
        return region(x,z)&&!wall(x,y+60,z,50,0)&&!wall(x,y+30,z,24,0);
    }
    bool land(const Path &path,bool loud=false){
        for(int n=0;n<5;n++){
            if(!body())return false;
            float h;
            if(!floorAt(x,y,z,h)||h>=y)return false;
            auto p=path[n];v=v-.35f+p.push-1;
            vx=v*sn(yaw)+p.side*sn(yaw+16384);
            vz=v*cs(yaw)+p.side*cs(yaw+16384);
            for(int q=1;q<=4;q++){
                x+=vx*.25f;y+=vy*.25f;z+=vz*.25f;
                if(!region(x,z)||wall(x,y+150,z,50,q)||wall(x,y+30,z,50,q))return false;
                floor=floorAt(x,y,z,h);
                if(!floor)return false;
                if(loud&&n==4)printf(" air q%d (%.9g %.9g %.9g) floor %d at %.9g\n",q,x,y,z,floor,h);
                if(y<=h){
                    y=h;
                    if(n!=4||q!=2||(floor!=1220&&floor!=1541)||!body())return false;
                    return floorAt(x,y,z,h)==floor&&h==y;
                }
            }
            vy-=4;
        }
        return false;
    }
    // Relative stick yaw and normalized magnitude on the first slide.
    // A centered stick does not depend on the prior stored slide yaw.
    int slide(bool loud=false,int d=0,float mag=0){
        float forward=cs(d),side=sn(d);
        if(forward<0)forward*=.5f+.5f*v/100.f;
        float loss=mag*forward*.02f+.98f;
        float speed=sqrtf(vx*vx+vz*vz);
        vx+=vz*mag*side*.05f;
        vz-=vx*mag*side*.05f;
        float now=sqrtf(vx*vx+vz*vz);
        vx=(vx*speed/now)*loss;
        vz=(vz*speed/now+10.f*ts[floor].z)*loss;
        Check check{0,0,0,0,loud};
        for(int q=1;q<=4;q++){
            x+=ts[floor].y*(vx*.25f);z+=ts[floor].y*(vz*.25f);
            if(loud)printf(" grade q%d intended %.9g %.9g\n",q,x,z);
            wall(x,y+30,z,24,q,check);
            wall(x,y+60,z,50,q,check);
            if(!region(x,z))return 0;
            float h;
            floor=floorAt(x,y,z,h);
            if(loud)printf(" grade q%d moved %.9g %.9g surface %d h %.9g\n",q,x,z,floor,h);
            if(!floor)return 0;
            if(y>h+100)return -check.pair;
            y=h;
        }
        return check.pair;
    }
};
void show(const Path &p,int expected){
    for(auto b:p)printf(" (%d,%d)",b.i,b.j);
    puts("");
    Arch state;
    if(!state.land(p,true))abort();
    printf("land (%.12g %.12g %.12g) speed %.10g vx %.9g vz %.9g floor %d\n",
           state.x,state.y,state.z,state.v,state.vx,state.vz,state.floor);
    int pair=state.slide(true);
    assert(pair==expected);
    printf("first pair %d slide vx %.9g vz %.9g\n",pair,state.vx,state.vz);
}
// Enclose two varied raw polls with independent ranges of push and side.
// All arithmetic operations are monotone for the given endpoint signs or
// take the hull of their four corner values. FMA is disabled.
struct I {
    float lo,hi;
    I(float a):lo(a),hi(a){}
    I(float a,float b):lo(a),hi(b){}
    I hull(float a)const{return I(min(lo,a),max(hi,a));}
};
I operator+(I a,I b){return {a.lo+b.lo,a.hi+b.hi};}
I operator-(I a,I b){return {a.lo-b.hi,a.hi-b.lo};}
I operator*(I a,I b){
    float p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
    return {min(min(p,q),min(r,s)),max(max(p,q),max(r,s))};
}
I operator/(I a,I b){
    assert(a.hi<0&&b.lo>0);
    return {a.lo/b.lo,a.hi/b.hi};
}
I norm(I x,I z){
    assert(x.hi<0&&z.hi<0);
    I v=x*x+z*z;
    return {sqrtf(v.lo),sqrtf(v.hi)};
}
struct PadRange{
    I push,side;
    PadRange(Pad p):push(p.push),side(p.side){}
    void add(Pad p){push=push.hull(p.push);side=side.hull(p.side);}
};
struct Box{
    I x=Arch{}.x,z=Arch{}.z,v=Arch{}.v,vx=0,vz=0;
    void air(PadRange p,int count){
        v=v-.35f+p.push-1;
        vx=v*sn(yaw)+p.side*sn(yaw+16384);
        vz=v*cs(yaw)+p.side*cs(yaw+16384);
        while(count--){x=x+vx*.25f;z=z+vz*.25f;}
    }
    bool pair(I steer)const{
        // Allow every slide stick direction and magnitude, independent
        // of both the slide yaw and camera. 0.95..1 covers the loss term.
        // Bucket the sine of the relative stick direction, keeping
        // magnitude independent. Match the game's multiplication order.
        I mag(0,1);
        I a=vx+vz*mag*steer*.05f;
        I b=vz-a*mag*steer*.05f;
        I old=norm(vx,vz),now=norm(a,b),loss(.95f,1.f);
        I u=a*old/now*loss;
        I w=(b*old/now+10.f*ts[1220].z)*loss;
        I r=x+ts[1220].y*(u*.25f);
        I q=z+ts[1220].y*(w*.25f);
        return r.lo<=1456.01f&&q.lo<=-2809.99f;
    }
};
void two(const vector<Pad>&options){
    map<pair<int,int>,PadRange> bins;
    for(auto p:options){
        auto k=make_pair(int(floorf(p.push*9)),int(floorf(p.side*3)));
        bins.try_emplace(k,p).first->second.add(p);
    }
    vector<PadRange> ranges;
    for(auto &p:bins)ranges.push_back(p.second);
    printf("air boxes %zu\n",ranges.size());
    for(int i=0;i<4;i++)for(int j=i+1;j<5;j++){
        int count=0;
        Box start;
        for(int k=0;k<i;k++)start.air(original[k],4);
        for(auto a:ranges){
            Box first=start;
            first.air(a,4);
            for(int k=i+1;k<j;k++)first.air(original[k],4);
            for(auto b:ranges){
                Box last=first;
                last.air(b,j==4?2:4);
                for(int k=j+1;k<5;k++)last.air(original[k],k==4?2:4);
                if(!last.pair({-1,1}))continue;
                for(int c=-16;c<16;c++)if(last.pair({c/16.f,(c+1)/16.f})){count++;break;}
            }
        }
        printf("varied %d,%d unresolved %d\n",i+533,j+533,count);
        assert(count==0);
    }
}
void check(const Path &p,int expected){
    Arch a;
    if(!a.land(p))abort();
    map<int,int> histogram;
    int lo=99999,hi=-99999,groups=0;
    bool hit=false;
    for(int d=-32768;d<32768;d+=16){
        Arch b=a;
        int pair=b.slide(false,d,1.f);
        histogram[pair]++;
        if(pair==24){
            if(!hit)groups++;
            lo=min(lo,d);
            hi=max(hi,d+15);
        }
        hit=pair==24;
    }
    printf("full relative yaw");
    for(auto [r,n]:histogram)printf(" %d:%d",r,n);
    printf(" groups %d span %d..%d\n",groups,lo,hi);
    assert(histogram[24]==expected&&histogram[0]==4096-expected);
}
int main(){
    init();checkRegion();
    assert(ts[1220].x==0&&ts[1541].x==0&&ts[1220].y==ts[1541].y&&ts[1220].z==ts[1541].z);
    Arch ref;
    assert(ref.land(original)&&ref.x==goalX&&ref.z==goalZ&&ref.v==54.159671783447266f);
    vector<Pad> options;
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++)options.emplace_back(i,j);
    for(int n=0;n<5;n++){
        int landed=0,paired=0;
        float low=0;
        for(auto b:options){
            auto p=original;p[n]=b;
            Arch a;
            if(!a.land(p))continue;
            low=min(low,a.z);
            landed++;
            paired+=a.slide()!=0;
        }
        printf("change %d clear %d lowest %.9g pair %d\n",n+533,landed,low,paired);
    }
    two(options);
    for(int i:{47,48}){
        Path p={Pad(i,110),Pad(56,110),Pad(75,110),original[3],original[4]};
        show(p,i==47?24:0);
        check(p,i==47?754:695);
    }
    Path all={Pad(34,86),Pad(84,102),Pad(-35,109),Pad(56,112),Pad(93,92)};
    show(all,24);
    check(all,2884);
}
