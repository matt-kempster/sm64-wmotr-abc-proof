// Remote slide. Ignore the previous support entirely. Does any
// no-lift launch get through every pre-bounce quarter without landing?
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Requires checked assertions and ordinary binary32."
#endif
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
namespace remote {
struct Goal {int f,age;float x,y,z,s;int a;};
I inter(I a,I b){return I(max(a.l,b.l),min(a.h,b.h));}
Step none(){return {{1e6,-1e6},{1e6,-1e6},{1e6,-1e6}};}
void add(Step& a,Step b){
    a={hull(a.x,b.x),hull(a.y,b.y),hull(a.z,b.z)};
}
// A selected static floor only changes when an earlier surface becomes
// eligible. Equal endpoint IDs guarantee one height on this entire band.
enum Test{Snap,Airborne,Ground};
struct Note{
    float gap=-1e6f;
    bool death=false;
    void add(int f,float h,I y){
        gap=max(gap,y.h-h);
        death|=!live(f);
    }
};
bool clip(Step& p, Test mode,int floor=0,Note* note=nullptr){
    assert(p.x.l>0&&p.z.l>0&&p.x.h<8191&&p.z.h<8191&&p.y.h<0);
    auto r=none();
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        auto test=[&](I y,float h,int f){
            if(note)note->add(f,h,y);
            if(mode==Snap){
                if(f!=floor||y.l>h)return;
                y.h=min(y.h,h);
            }else{
                float cut=mode==Ground?h+100.f:h;
                if(y.h<=cut)return;
                y.l=max(y.l,cut);
            }
            add(r,{inter(p.x,I(x,x+1)),y,inter(p.z,I(z,z+1))});
        };
        float lo,hi;int a=floorAt(x,p.y.l,z,lo),b=floorAt(x,p.y.h,z,hi);
        assert(a&&b);
        if(a==b)test(p.y,lo,a);
        else for(int j=int(p.y.l);j<=int(p.y.h);j++){
            float h;int f=floorAt(x,j,z,h);assert(f);
            test(inter(p.y,I(j-1,j)),h,f);
        }
    }
    if(r.y.l>r.y.h)return false;
    p=r;return true;
}
// Return -2 for an inadmissible terminal snap, -1 for an earlier
// forced landing, 0 for an inadequate takeoff drop and 1 for an
// unresolved interval. "baseline" repeats rebound19's loose flight.
int reverse(Goal g,Step& p,int q,int da,float ds,bool baseline,Note& note, int& stopped){
    stopped=0;
    if(!baseline&&!clip(p,Snap,g.f))return -2;
    I S=I(g.s)+I(-ds,ds);
    bool first=true;
    for(int j=g.age;j>=1;j--){
        int k=g.age-j;
        I vx(1e6,-1e6),vz(1e6,-1e6),speed=S+I(-.16f*k,2.86f*k);
        for(int a=((g.a-da-513*k)&~15);a<=g.a+da+513*k;a+=16){
            vx=hull(vx,speed*sn(a));vz=hull(vz,speed*cs(a));
        }
        for(int i=0;i<(k?4:q);i++){
            // p is the position after both wall pushes for this quarter.
            // Any earlier floor contact would end perform_air_step.
            if(!baseline&&!first&&!clip(p,Airborne)){
                stopped=4*(j-1)+(k?4:q)-i;
                return -1;
            }
            first=false;
            pre(p,30,50);pre(p,150,50);
            p.x=p.x-vx*.25f+I(-.002f,.002f);p.z=p.z-vz*.25f+I(-.002f,.002f);
            // Before gravity, update j moves by -4*(j-1) per frame.
            // Gravity follows the quarter loop even on the rebound.
            p.y=p.y+float(j-1)+I(-.002f,.002f);
        }
        pre(p,30,24);pre(p,60,50);
    }
    auto end=p;
    return clip(end,Ground,0,&note)?1:0;
}
int checks=0,loose=0,opened=0;
void check(int id,Goal g,float radius,float ds,int da,int slices){
    I X=I(g.x)+I(-radius,radius),Z=I(g.z)+I(-radius,radius);
    I H(1e5,-1e5);
    for(int x=int(X.l);x<=int(X.h);x++)
    for(int z=int(Z.l);z<=int(Z.h);z++)if(ts[g.f].contains(x,z))
        H=hull(H,I(ts[g.f].floor(x,z)));
    assert(H.l<=g.y && H.h>=g.y);
    I Y=H+I(-79.05f,.02f);
    for(int q=1;q<=4;q++){
        auto r=none();
        Step full{X,Y,Z};
        Note old,note;
        int stopped,mask=0;
        bool base=reverse(g,full,q,da,ds,true,old,stopped)>0;
        loose+=base;
        int counts[4]={};
        for(int j=0;j<slices;j++){
            I y(j?Y.l+Y.w()*j/slices:Y.l,j+1==slices?Y.h:Y.l+Y.w()*(j+1)/slices);
            Step p{X,y,Z};
            int status=reverse(g,p,q,da,ds,false,note,stopped);
            if(stopped)mask|=1<<(stopped-1);
            if(id==10&&q==1&&slices==1&&stopped==1){
                // The wide, single-interval pass has a simple witness.
                assert(p.x.l>=3521&&p.x.h<3612&&p.z.l>=6807&&p.z.h<6850);
                assert(p.y.l>=-531&&p.y.h<=-523);
                for(int x=3521;x<=3611;x++)for(int z=6807;z<=6849;z++)
                for(int y=-531;y<=-523;y++){
                    float h;int f=floorAt(x,y,z,h);assert(f==1616&&h>=-510&&h<=-486);
                }
                fprintf(stderr,"10 q1 first quarter X %.9g..%.9g Y %.9g..%.9g Z %.9g..%.9g floor 1616\n",
                        p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
            }
            counts[status+2]++;
            if(status>=0)add(r,p);
        }
        checks++;opened+=counts[3]>0;
        printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,",id,g.f,g.age,q,base,counts[0],counts[1],mask,counts[2],counts[3]);
        if(counts[2]+counts[3])
            printf("%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%d\n",r.x.l,r.x.h,r.y.l,r.y.h,r.z.l,r.z.h,note.gap,note.death);
        else puts(",,,,,,,");
    }
}
}
int main(int argc,char**argv){
    assert(argc==4);setup();
    using remote::Goal;
    vector<Goal> rows;
    ifstream in(argv[1]);assert(in);string line;
    getline(in,line);
    while(getline(in,line)){
        Goal g;assert(sscanf(line.c_str(),"%d,%d,%f,%f,%f,%f,%d",&g.f,&g.age,&g.x,&g.y,&g.z,&g.s,&g.a)==7);
        rows.push_back(g);
    }
    assert(rows.size()==18);
    const Goal jp{1601,2,4573.7958984375f,-403.5018310546875f,5935.4306640625f,305.363311767578125f,32573};
    rows.push_back(jp);
    ifstream log(argv[2]);assert(log);int group=0;
    while(getline(log,line)){
        if(line.rfind("trials ",0)==0){group++;continue;}
        Goal g;
        if(group!=1||sscanf(line.c_str(),"contact %d %d %f %f %f %d",&g.f,&g.age,&g.x,&g.z,&g.s,&g.a)!=6||g.f!=1601)continue;
        if(g.x==jp.x&&g.z==jp.z&&g.s==jp.s&&g.a==jp.a&&g.age==jp.age)continue;
        g.y=ts[g.f].floor(g.x,g.z);
        rows.push_back(g);
    }
    assert(rows.size()==41);
    int slices=atoi(argv[3]);assert(slices>0);
    puts("id,floor,age,quarter,loose_drop,snap_fail,early_landing,earlier_quarter_mask,drop_fail,open,xlo,xhi,ylo,yhi,zlo,zhi,drop_upper,death_plane");
    for(int j=0;j<41;j++)remote::check(j+1,rows[j],1,.125f,16,slices);
    fprintf(stderr,"%d cases %d loose %d open\n",remote::checks,remote::loose,remote::opened);
    assert(remote::checks==164&&remote::loose==70);
    if(slices==8)assert(!remote::opened);
}
