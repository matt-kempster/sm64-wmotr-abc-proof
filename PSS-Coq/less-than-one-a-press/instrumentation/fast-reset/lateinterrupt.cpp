// Can a canceled quarter rescue the post-rebound flight?
// Run once per surface table. No emulator or generated data changes.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use ordinary floating point with assertions enabled."
#endif
#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
namespace interrupts {
using late::empty;
using late::broad;
bool insideMap(Step p){
    return inrange(int(p.x.l),int(p.z.l))&&inrange(int(p.x.h),int(p.z.h));
}
void wall(Step& p,float up,float r){
    if(!insideMap(p)){p.show();puts(" off map before wall");fflush(stdout);abort();}
    pushBox(p,up,r);
}
// The engine casts X/Z to short before the triangle tests. Grant one
// extra unit on every horizontal side. No ordering assumption is needed.
void check(Step p){
    assert(insideMap(p)&&p.y.l>=-2120&&p.y.h<=0);
    for(auto &t:ts)if(t.id&&t.y<-.01f){
        I x=empty,z=empty;
        for(auto &v:t.v){x=hull(x,v.x);z=hull(z,v.z);}
        assert(!(x+I(-1,1)).meets(p.x)||!(z+I(-1,1)).meets(p.z));
    }
}
// These two death-plane triangles span every integer map coordinate.
// Verify floor availability separately throughout the last-quarter
// query boxes. A floor eligible at the lowest Y remains eligible above.
void floorCheck(Step p){
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        float h;
        assert(ts[1652].contains(x,z)||ts[1653].contains(x,z));
        assert(floorAt(x,p.y.l,z,h)!=0);
    }
}
void rise(const string& dir,const char* logpath){
    auto rows=late::centers(dir,logpath);
    ifstream in(dir+"/late1541.csv");string line;assert(in&&getline(in,line));
    set<int> seen;
    Step totals=late::none;
    while(getline(in,line)){
        int id=stoi(line);
        if(!seen.insert(id).second)continue;
        auto g=rows.at(id-1);
        I x(g.x-1,g.x+1),z(g.z-1,g.z+1);
        Step p{x,late::height(g.f,x,z),z};
        assert(g.age<=3&&g.age>=2);
        // While vy>=0 the timer cannot yet switch actions. The step
        // begins with both frame-start wall queries, then four quarters.
        for(int j=1;j<=10;j++){
            wall(p,60,50);wall(p,30,24);
            I vx=empty,vz=empty,speed(g.s-.125f-2.86f*j,g.s+.125f+.16f*j);
            for(int d=(g.a-16-513*j)&~15;d<=g.a+16+513*j;d+=16){
                vx=hull(vx,speed*sn(d));vz=hull(vz,speed*cs(d));
            }
            for(int q=1;q<=4;q++){
                p.x=p.x+vx*.25f+I(-.002,.002);
                p.z=p.z+vz*.25f+I(-.002,.002);
                p.y=p.y+I(0,37.5f-4.f*(j-1))*.25f;
                wall(p,150,50);wall(p,30,50);
                check(p);
                late::unite(totals,p);
            }
        }
    }
    assert(seen.size()==25);
    printf("rising %d",int(seen.size()));totals.show();puts("");
}
void last(){
    I vx=empty,vz=empty;
    for(int d=broad.low&~15;d<=broad.high;d+=16){
        vx=hull(vx,broad.speed*sn(d)+I(-10,10)*sn(d+16384));
        vz=hull(vz,broad.speed*cs(d)+I(-10,10)*cs(d+16384));
    }
    I dx=vx*.25f+I(-.002,.002),dz=vz*.25f+I(-.002,.002);
    I h=late::height(1541,broad.x,broad.z);
    assert(h.l>=-1944&&h.h<=-1940);
    Step p{broad.x,{-2024,-1940},broad.z};
    for(int k=0;k<4;k++){
        Step hull0=late::none;
        // k=0 covers a canceled landing itself on stored floor 1541.
        // Otherwise reverse k accepted quarters through a normal snap.
        for(int l=k?-2024:-2112;l<(k?-1859:0);l+=24){
            Step a{p.x+dx,I(l,l+24),p.z+dz};
            wall(a,150,50);wall(a,30,50);
            check(a);
            late::unite(hull0,a);
        }
        floorCheck(hull0);
        printf("k=%d",k);hull0.show();puts("");
        pre(p,30,50);pre(p,150,50);
        p.x=p.x-dx;p.z=p.z-dz;p.y=p.y+I(0,18.753);
    }
}
}
int main(int n,char** args){
    assert(n==3);setup();
    interrupts::last();
    interrupts::rise(args[1],args[2]);
    return 0;
}
