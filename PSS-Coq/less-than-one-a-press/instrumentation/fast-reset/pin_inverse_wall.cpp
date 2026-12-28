// Direct-ground exit survey at Rory's pin. All starts are supplied.
// This file uses static geometry and the pre-existing calculator only.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

// Include at least 12 continuous braking updates even if already over 315.
// Charge endpoints are diagnostic. No release or star interaction is modeled.
bool hold(M m){
    for(int i=1; i<=320; ++i){
        Pin p;
        if(update(m,p))return false;
        if(i>=12 && m.s>=315.1f)return m.f==1541&&m.x>1478&&m.x<1481&&m.z<-2785;
    }
    return false;
}

struct Range {
    int count=0;
    float xmin=1e9f, xmax=-1e9f, zmin=1e9f, zmax=-1e9f;
    void add(float x,float z){
        count++;
        xmin=min(xmin,x);xmax=max(xmax,x);
        zmin=min(zmin,z);zmax=max(zmax,z);
    }
};

// Enumerate upper probes generously, before considering any lower
// displacement or actual likelihood of Mario arriving at this point.
// Count only outcomes with the pin road selected. The reported intervals
// are bounding boxes of samples, not a complete real-valued image.
void census(){
    int count=0;
    map<int,Range> ranges;
    for(auto &t:ts){
        if(!t.id || fabsf(t.y)>.01f)continue;
        count++;
        int x0=10000,x1=-10000,z0=10000,z1=-10000;
        for(auto v:t.v){
            x0=min(x0,v.x);x1=max(x1,v.x);
            z0=min(z0,v.z);z1=max(z1,v.z);
        }
        if(x1<1256||x0>2476||z1< -3011||z0> -1277)continue;
        for(int h=max(-2000,t.low);h<=min(-1650,t.high);h+=5){
            for(int k=t.proj?z0:x0;k<=(t.proj?z1:x1);k++){
                for(int d=-50;d<=50;d+=5){
                    float x=t.proj?(d-t.o-t.y*h-t.z*k)/t.x:k;
                    float z=t.proj?k:(d-t.o-t.y*h-t.x*k)/t.z;
                    int r=wall(x,h,z,50,4);
                    if(r!=t.id)continue;
                    float height;
                    int f=floorAt(x,h-60,z,height);
                    if(!deck(f)||h-60>height+100)continue;
                    ranges[r].add(x,z);
                }
            }
        }
    }
    printf("checked %d static walls\n",count);
    assert(count==606);
    for(auto &[i,r]:ranges)
        printf("last %d samples %d X %.5f..%.5f Z %.5f..%.5f\n",i,r.count,r.xmin,r.xmax,r.zmin,r.zmax);
}

// Every surveyed outgoing direction is independent of whether the
// preceding motion can physically hit the wall. Ordinary turn required.
void fan(int wallId,float x,int z0,int z1,int speedLo,int speedHi,int den,
         int yawLo,int yawHi,int maxDelay){
    int64_t tests=0,success=0;
    M best{};int delay=-1;
    #pragma omp parallel for num_threads(3) schedule(dynamic) reduction(+:tests,success)
    for(int z=z0;z<=z1;z++){
        M out{x,-1800.f,float(z),0,0,0};
        out.f=floorAt(out.x,out.y,out.z,out.y);
        assert(deck(out.f));
        for(int i=speedLo*den;i<=speedHi*den;i++)for(int h=yawLo;h<=yawHi;h+=16){
            int incoming=s16(2*ts[wallId].ang-h);
            int d=abs(int(s16(ts[wallId].ang-incoming)));
            if(d>=10922&&d<=21845)continue;
            out.a=h;out.s=float(i)/den;
            M m=out;
            for(int wait=0;wait<=maxDelay;wait++){
                if(wait && (frame(m)||!deck(m.f)))break;
                tests++;
                if(!hold(m))continue;
                success++;
                #pragma omp critical
                if(delay<0 || tie(out.s,out.z,out.a,wait)<tie(best.s,best.z,best.a,delay)){
                    best=out;delay=wait;
                }
            }
        }
    }
    printf("wall %d x %.0f z %d..%d speed %d..%d/%d yaw %d..%d delay 0..%d tests %lld holds %lld",
        wallId,x,z0,z1,speedLo,speedHi,den,yawLo,yawHi,maxDelay,(long long)tests,(long long)success);
    if(success){best.print();printf(" after %d intermediate moves",delay);}
    puts("");
}


void compare(){
    M ref{1966.60266f,-1895.5116f,-2314.60107f,288,-24368,1541};
    float zx=ref.z+(2225-ref.x)*cs(ref.a)/sn(ref.a);
    printf("line X2225 at Z %.9g\n",zx);
    for(int h:{-24368,-24075}){
        float s0=h==-24368?288:295.8f;
        int wins=0;
        M first{},last{};
        M near{};
        for(int i=0;i<=400*32;i++){
            M m{2225,-1800,-2250+i/32.f,s0,h,0};
            m.f=floorAt(m.x,m.y,m.z,m.y);
            if(!hold(m))continue;
            if(!wins)first=m;
            last=m;wins++;
            float rawX=2275,rawZ=m.z;
            assert(wall(rawX,m.y+60,rawZ,50,4)==0);
        }
        printf("angle %d fixed speed holds %d",h,wins);
        if(wins){printf(" first");first.print();printf(" last");last.print();}
        puts("");
        assert(wins==(h==-24368?0:819));
        if(h==-24075){
            M a=start(s0,h);
            for(int j=0;j<154;j++){Pin p;assert(update(a,p)==0);}
            int match=0;
            for(int j=0;j<wins;j++){
                M b=first;b.z=first.z+j/32.f;
                b.f=floorAt(b.x,b.y,b.z,b.y);
                for(int k=0;k<154;k++){Pin p;assert(update(b,p)==0);}
                if(tie(a.x,a.y,a.z,a.a,a.s,a.f)==tie(b.x,b.y,b.z,b.a,b.s,b.f))match++;
            }
            printf("reference brake state");a.print();printf(" exact matches %d\n",match);
        }
        float diff=10000;
        for(int i=0;i<=400*4;i++){
            for(int j=0;j<=32*8;j++){
                M m{2225,-1800,-2250+i/4.f,282+j/8.f,h,0};
                m.f=floorAt(m.x,m.y,m.z,m.y);
                if(abs(m.s-s0)>=diff||!hold(m))continue;
                diff=abs(m.s-s0);near=m;
            }
        }
        printf("closest speed");near.print();puts("");
    }
}
void obstacle(){
    M m{2275,-1800,-1769,321.5f,-25760,0};
    m.f=floorAt(m.x,m.y,m.z,m.y);
    assert(hold(m));
    float x=2275,z=-1745;
    int a=s16(2*ts[1663].ang-m.a);
    float prevX=x+ts[m.f].y*(m.s*sn(a)*.25f),prevZ=z+ts[m.f].y*(m.s*cs(a)*.25f);
    float h;
    int prev=floorAt(prevX,m.y,prevZ,h);
    int lo=wall(x,m.y+30,z,24,4);
    int hi=wall(x,m.y+60,z,50,4);
    assert(hi==1663 && lo==0 && x==m.x && z==m.z && prev==1652 && h==-8191.f);
    printf("end query X %.6f Z %.6f lower %d upper %d, Y %.6f, predecessor at %.6f %.6f floor %d Y %.6f\n",x,z,lo,hi,m.y+60,prevX,prevZ,prev,h);
}

int main(){
    init();
    compare();
    obstacle();
    census();
    fan(1662,2225,-1719,-1668,281,419,1,-32768,-16400,5);
    fan(1662,2225,-1719,-1668,320,381,32,-26880,-25920,0);
    fan(1663,2275,-1769,-1769,281,419,8,-28000,-23008,0);
    fan(1663,2225,-1769,-1769,281,419,8,-28000,-23008,0);
    fan(1690,1456,-1769,-1769,281,419,1,-32768,-16400,5);
    fan(894,1456,-2760,-2760,281,419,1,-32768,-16400,5);
    fan(881,2275,-2760,-2760,281,419,1,-32768,-16400,5);
}
