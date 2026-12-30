// Local entry envelopes for the 18 aimed 1606 contacts and all 23 aimed 1601s.
// Cover every point of the box at once. Independent bounds can add spurious
// supports. The inverse pass can exclude a family, never establish access.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Requires checked assertions and ordinary binary32."
#endif
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
struct Goal{int f,age;float x,y,z,s;int a;};

// Convert the interval before the optional frame-start pushes into a
// box for the integer floor query and the exact projected triangle.
// prev.y already includes a unit of support slack; allow another 1/8
// for Plane32.accurate. Round all bounds out, including an extra .01.
struct Region{
    int x,X,y,Y,z,Z;
    explicit Region(Step p):
        x(floor(double(p.x.l)-.01)),X(ceil(double(p.x.h)+.01)),
        y(floor(double(p.y.l)-.14)),Y(ceil(double(p.y.h)+.14)),
        z(floor(double(p.z.l)-.01)),Z(ceil(double(p.z.h)+.01)){}
    bool site() const {
        return (x>=3770&&X<=4232&&z>=6668&&Z<=6990&&y>=-570&&Y<=-480&&
                15*x+36*z-100*Y>=351000) ||
               (x>=3280&&X<=3800&&z>=6775&&Z<=7330&&y>=-610&&Y<=-500&&
                7*x+39*z-100*Y>=341300) ||
               (x>=3380&&X<=4650&&z>=6000&&Z<=7240&&y>=-610&&Y<=-480&&
                14*x-100*Y>=107400);
    }
};
void check(int id,Goal g,float radius,float ds,int da){
    I X=I(g.x)+I(-radius,radius),Z=I(g.z)+I(-radius,radius);
    I S=I(g.s)+I(-ds,ds),H(1e5,-1e5);
    for(int x=int(X.l);x<=int(X.h);x++)
    for(int z=int(Z.l);z<=int(Z.h);z++)if(ts[g.f].contains(x,z))
        H=hull(H,I(ts[g.f].floor(x,z)));
    assert(H.l<=g.y && H.h>=g.y);
    assert(S.h<=360.4f && g.age>=1 && g.age<=3);
    for(int q=1;q<=4;q++){
        // Up to 79.02 below contact for an accepted snap (Headroom).
        // Reverse the final q quarters, then each full airborne update.
        // Each air update changes speed by [-2.853,+.153] or less and
        // turns up to 513 yaw units, with no sign change. No air stalls.
        Step p{X,H+I(-79.05f,.02f),Z};
        for(int j=g.age;j>=1;j--){
            int k=g.age-j;
            I vx(1e6,-1e6),vz(1e6,-1e6),speed=S+I(-.16f*k,2.86f*k);
            for(int a=((g.a-da-513*k)&~15);a<=g.a+da+513*k;a+=16){
                vx=hull(vx,speed*sn(a));vz=hull(vz,speed*cs(a));
            }
            for(int i=0;i<(k?4:q);i++){
                pre(p,30,50);pre(p,150,50);
                p.x=p.x-vx*.25f+I(-.002f,.002f);p.z=p.z-vz*.25f+I(-.002f,.002f);
                p.y=p.y+float(j-1)+I(-.002f,.002f);
            }
            pre(p,30,24);pre(p,60,50);
        }
        Step launch=p;
        // Positive X,Z throughout. If the first and last Y queries select
        // the same floor, no other can win in between (fixed scan order).
        // Otherwise retain all heights. Ignore the ceiling.
        assert(p.y.h<0 && p.x.l>1&&p.z.l>1&&p.x.h<8190&&p.z.h<8190);
        // Rebound19.dry rules out a 100-unit drop on any live face.
        // Only retain ranges that can select the death plane.
        assert(p.y.l>=-8192 && p.y.h<=0 && int(p.x.l)>=3380 && int(p.x.h)<=4650 &&
               int(p.z.l)>=6000 && int(p.z.h)<=7240 &&
               14*int(p.x.l)-100*double(p.y.h)>=99000);
        I drop(1e5,-1e5);
        float gap=-1e6;
        for(int x=int(p.x.l);x<=int(p.x.h);x++)
        for(int z=int(p.z.l);z<=int(p.z.h);z++){
            float h0,h1;int a=floorAt(x,p.y.l,z,h0),b=floorAt(x,p.y.h,z,h1);
            if(a==b){
                assert(a);
                gap=max(gap,p.y.h-h0);
                if(live(a))assert(p.y.h<=h0+100.f);
                else drop=hull(drop,p.y);
            } else for(int y=int(p.y.l);y<=int(p.y.h);y++){
                float h;int f=floorAt(x,y,z,h);
                assert(f);
                I level(max(p.y.l,float(y-1)),min(p.y.h,float(y)));
                gap=max(gap,level.h-h);
                if(live(f))assert(level.h<=h+100.f);
                else drop=hull(drop,level);
            }
        }
        printf("%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,",
               id,g.f,g.age,q,launch.x.l,launch.x.h,launch.y.l,launch.y.h,launch.z.l,launch.z.h,gap);
        if(drop.l>drop.h){
            bool road=p.x.l>=4544&&p.x.h<=4584&&p.z.l>=6314&&p.z.h<=6551&&
                      p.y.l>=-483&&p.y.h<=-399;
            if(id==19)assert(road);
            printf("%s,,,,,,\n",road?"road1602":"live");
            continue;
        }
        // Undo final ground walls. Allow arbitrary travel azimuth even
        // if it disagrees with facing. Rebound19.budget bounds both axes.
        p.y=drop;pre(p,60,50);pre(p,30,24);
        Step prev{p.x+I(-94,94),p.y+I(-1,1),p.z+I(-94,94)};
        // The first ground quarter may have two additional frame-start
        // wall pushes between last support and movement. pre includes
        // the unpushed case too. Keep the full height interval.
        pre(prev,30,24);pre(prev,60,50);
        Region r(prev);
        // Independent enumeration of every candidate in the mesh.
        bool found=false;
        for(int f:supports(prev,false)){
            auto &t=ts[f];
            for(int x=int(prev.x.l);x<=int(prev.x.h)&&!found;x++)
            for(int z=int(prev.z.l);z<=int(prev.z.h);z++){
                if(!t.contains(x,z))continue;
                float h=t.floor(x,z);
                if(prev.y.l<=h && h<=prev.y.h){found=true;break;}
            }
        }
        assert(!found && r.site());
        printf("%s,%d,%d,%d,%d,%d,%d\n","separated",
               r.x,r.X,r.y,r.Y,r.z,r.Z);
    }
}
int main(int argc,char**argv){
    assert(argc==2||argc==3);setup();
    ifstream in(argv[1]);assert(in);string line;
    puts("id,floor,age,q,xlo,xhi,ylo,yhi,zlo,zhi,gap_upper,screen,sxlo,sxhi,sylo,syhi,szlo,szhi");
    auto run=[](int id,Goal g){check(id,g,1,.125f,16);};
    getline(in,line);int i=0;
    while(getline(in,line)){
        Goal g;assert(sscanf(line.c_str(),"%d,%d,%f,%f,%f,%f,%d",&g.f,&g.age,&g.x,&g.y,&g.z,&g.s,&g.a)==7);
        run(++i,g);
    }
    assert(i==18);
    const Goal jp{1601,2,4573.7958984375f,-403.5018310546875f,5935.4306640625f,305.363311767578125f,32573};
    run(++i,jp);
    if(argc==3){
        ifstream log(argv[2]);assert(log);int group=0;
        while(getline(log,line)){
            if(line.rfind("trials ",0)==0){group++;continue;}
            Goal g;
            if(group!=1||sscanf(line.c_str(),"contact %d %d %f %f %f %d",&g.f,&g.age,&g.x,&g.z,&g.s,&g.a)!=6||g.f!=1601)continue;
            if(g.x==jp.x&&g.z==jp.z&&g.s==jp.s&&g.a==jp.a&&g.age==jp.age)continue;
            g.y=ts[g.f].floor(g.x,g.z);
            run(++i,g);
        }
        assert(i==41);
    }
}
