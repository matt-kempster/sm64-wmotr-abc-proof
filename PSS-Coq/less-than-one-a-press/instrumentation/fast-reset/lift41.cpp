// Does a nonzero launch velocity fit the 41 fixed post-bounce targets?
// Like remote19air.cpp, grant the launch with no prior support or heading.
// The second and third tests deliberately discard the required bounce speed.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Requires assertions and ordinary binary32."
#endif
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"

namespace lift {
static_assert(sizeof(float)==4 && numeric_limits<float>::is_iec559);
struct Goal {int f,age;float x,y,z,s;int a;};
float gravity(float v){return max(-75.f,v-4.f);}
float after(float v,int age){
    for(int i=0;i<age;i++)v=gravity(v);
    return v;
}
// Increasing keys for all finite binary32 numbers, including both zeros.
// Gravity and the terminal cap are monotone. Look for the first value
// hitting the target and the first one strictly above it.
float decode(uint32_t key){
    uint32_t bits=key&0x80000000u ? key^0x80000000u : ~key;
    float f;
    memcpy(&f,&bits,sizeof f);
    return f;
}
I exact(int age){
    const float target=-4.f*age;
    auto first=[&](bool strict){
        uint32_t lo=0x00800000u,hi=0xff7fffffu;
        while(lo<hi){
            const auto mid=lo+(hi-lo)/2;
            float w=after(decode(mid),age);
            if(strict?w>target:w>=target)hi=mid;
            else lo=mid+1;
        }
        return lo;
    };
    auto lo=first(false),hi=first(true)-1;
    assert(lo<=hi&&after(decode(lo-1),age)<target&&after(decode(hi+1),age)>target);
    assert(-after(decode(lo),age)/2.f==2.f*age&&-after(decode(hi),age)/2.f==2.f*age);
    return {decode(lo),decode(hi)};
}

I clip(I a,I b){return {max(a.l,b.l),min(a.h,b.h)};}
enum Mode {Snap,Fly,Launch};
// At fixed integer X/Z the first eligible surface can only move earlier
// through the ordered list as Y increases. Distinct endpoint IDs require
// subdivision by truncated integer Y. All queries here have negative Y.
bool floorCheck(Step& p,Mode mode,int target,float &drop){
    assert(0<p.x.l&&p.x.h<8191&&0<p.z.l&&p.z.h<8191&&p.y.h<0);
    I none(1e6,-1e6);
    Step box{none,none,none};
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        auto accept=[&](I y,float h,int f){
            if(mode==Snap){
                if(f!=target||y.l>h)return;
                y.h=min(y.h,h);
            }else{
                if(mode==Launch)drop=max(drop,y.h-h);
                float limit=mode==Fly?h:h+100.f;
                if(y.h<=limit)return;
                y.l=max(y.l,nextafterf(limit,INFINITY));
            }
            box.x=hull(box.x,clip(p.x,{float(x),float(x+1)}));
            box.z=hull(box.z,clip(p.z,{float(z),float(z+1)}));
            box.y=hull(box.y,y);
        };
        float lo,hi;
        int a=floorAt(x,p.y.l,z,lo),b=floorAt(x,p.y.h,z,hi);
        assert(a&&b);
        if(a==b)accept(p.y,lo,a);
        else for(int j=int(p.y.l);j<=int(p.y.h);j++){
            float h;int f=floorAt(x,j,z,h);assert(f);
            I cell=clip(p.y,{nextafterf(float(j-1),INFINITY),float(j)});
            if(cell.l<=cell.h)accept(cell,h,f);
        }
    }
    if(box.y.l>box.y.h)return false;
    p=box;return true;
}
enum Outcome {NoSnap,Early,NoDrop,Open};
// Exact binary32 inverse of one Y movement. Negative-integer floor
// boundaries are strict on the low side. Even a tiny outward pad can
// invent an extra integer bucket near a one-unit quarter ascent.
I undoY(I y,I dy){
    auto first=[&](bool upper){
        uint32_t lo=0x00800000u,hi=0xff7fffffu;
        while(lo<hi){
            const auto mid=lo+(hi-lo)/2;
            float v=decode(mid);
            bool in=upper?(v+dy.l>y.h):(v+dy.h>=y.l);
            if(in)hi=mid;
            else lo=mid+1;
        }
        return decode(upper?lo-1:lo);
    };
    return {first(false),first(true)};
}
// Velocities before this air update's quarter loop. Gravity runs after
// the loop, even when its first quarter is already the rebound.
Outcome test(Goal g,Step p,int q,I initial,float &drop){
    if(!floorCheck(p,Snap,g.f,drop))return NoSnap;
    I S=I(g.s)+I(-.125f,.125f),pad(-.002f,.002f);
    bool first=true;
    for(int j=g.age;j>=1;j--){
        int k=g.age-j;
        I vx(1e6,-1e6),vz(1e6,-1e6),speed=S+I(-.16f*k,2.86f*k);
        for(int a=((g.a-16-513*k)&~15);a<=g.a+16+513*k;a+=16){
            vx=hull(vx,speed*sn(a));vz=hull(vz,speed*cs(a));
        }
        I dy(after(initial.l,j-1)*.25f,after(initial.h,j-1)*.25f);
        for(int i=0;i<(k?4:q);i++){
            if(!first&&!floorCheck(p,Fly,0,drop))return Early;
            first=false;
            pre(p,30,50);pre(p,150,50);
            p.x=p.x-vx*.25f+pad;p.z=p.z-vz*.25f+pad;
            p.y=undoY(p.y,dy);
            if(p.y.l>p.y.h)return Early;
        }
        pre(p,30,24);pre(p,60,50);
    }
    return floorCheck(p,Launch,0,drop)?Open:NoDrop;
}
struct Result {
    int n[4]={};
    float drop=-1e6f;
    void print()const{
        printf(",%d,%d,%d,%d,",n[0],n[1],n[2],n[3]);
        if(n[2]+n[3])printf("%.9g",drop);
    }
};
Result sweep(Goal g,int q,I velocity,int slices=8){
    I X=I(g.x)+I(-1.f,1.f),Z=I(g.z)+I(-1.f,1.f);
    I H(1e5,-1e5);
    for(int x=int(X.l);x<=int(X.h);x++)
    for(int z=int(Z.l);z<=int(Z.h);z++)if(ts[g.f].contains(x,z))
        H=hull(H,I(ts[g.f].floor(x,z)));
    assert(H.l<=g.y && H.h>=g.y);
    I Y=H+I(-79.05f,.02f);
    Result r;
    for(int j=0;j<slices;j++){
        I y(j?Y.l+Y.w()*j/slices:Y.l,j+1==slices?Y.h:Y.l+Y.w()*(j+1)/slices);
        auto code=test(g,{X,y,Z},q,velocity,r.drop);
        r.n[code]++;
    }
    return r;
}
struct Timing {int n,q;};
vector<Timing> readSchedule(const char* path,const vector<Goal>& rows){
    vector<Timing> table;
    for(const char* file:{"rebound19forward.csv","rebound19extra.csv"}){
        ifstream in(string(path)+"/"+file);assert(in);
        string line;getline(in,line);
        while(getline(in,line)){
            replace(line.begin(),line.end(),',',' ');
            istringstream s(line);
            int id,f,age,a,count,first,split,last;
            float speed,vy,xl,xh,yl,yh,zl,zh;
            Timing t{};
            assert(s>>id>>f>>age>>speed>>a>>vy>>xl>>xh>>yl>>yh>>zl>>zh>>count
                    >>first>>split>>last>>t.n>>t.q);
            assert(id==int(table.size())+1&&id<=41&&t.n>=30&&t.n<=31&&t.q>=1&&t.q<=4);
            Goal g=rows.at(id-1);
            assert(f==g.f&&age==g.age&&speed==g.s&&a==g.a&&vy==2.f*age);
            assert(g.x-1<=xl&&xh<=g.x+1&&g.z-1<=zl&&zh<=g.z+1);
            table.push_back(t);
        }
    }
    assert(table.size()==41);return table;
}
// Grant any steering after the rebound, but retain the scheduled time
// and landing rectangle on 1541. Higher launch velocity yields lower
// post-bounce velocity and a lower Y at the specified quarter.
I compatible(Goal g,Timing t){
    I start(1e5,-1e5),end(1e5,-1e5);
    for(int x=int(g.x-1);x<=int(g.x+1);x++)
    for(int z=int(g.z-1);z<=int(g.z+1);z++)if(ts[g.f].contains(x,z))
        start=hull(start,I(ts[g.f].floor(x,z)));
    for(int x=1493;x<=1495;x++)for(int z=-2787;z<=-2785;z++){
        assert(ts[1541].contains(x,z));
        end=hull(end,I(ts[1541].floor(x,z)));
    }
    // The floor tolerance is 78 with truncation of negative Y.
    end.l-=79.05f;
    auto finalY=[&](float y,float initial){
        float vy=-after(initial,g.age)/2.f;
        for(int j=0;j<=t.n;j++){
            for(int a=0;a<(j==t.n?t.q:4);a++)y+=vy*.25f;
            vy=gravity(vy);
        }
        return y;
    };
    // Search a larger interval then intersect with [-75,4*age].
    auto bound=[&](bool upper){
        uint32_t lo=0x3c7fffffu,hi=0xc3800000u; // [-256,256]
        while(lo<hi){
            auto mid=lo+(hi-lo)/2;
            float v=decode(mid);
            bool take=upper?finalY(start.h,v)<end.l:finalY(start.l,v)<=end.h;
            if(take)hi=mid;
            else lo=mid+1;
        }
        return decode(upper?lo-1:lo);
    };
    I launch(max(-75.f,bound(false)),min(4.f*g.age,bound(true)));
    assert(launch.l<=0&&launch.h>=0);
    return launch;
}
// Left-first bisection in speed magnitude. If a broad interval leaves
// openings, continue until the first unresolved bin is at most 1/16
// unit wide. Smaller magnitudes have all failed the inverse test.
bool nearest(Goal g,int q,bool up,float lo,float hi,float& bound){
    I band=up?I(lo,hi):I(-hi,-lo);
    if(!sweep(g,q,band,32).n[Open])return false;
    if(hi-lo<=1.f/16){
        bound=lo;return true;
    }
    float mid=(lo+hi)*.5f;
    return nearest(g,q,up,lo,mid,bound)||nearest(g,q,up,mid,hi,bound);
}
}
int main(int argc,char**argv){
    using namespace lift;
    assert(argc==4);setup();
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
    auto plans=readSchedule(argv[3],rows);
    for(int i=1;i<=3;i++){
        I v=exact(i);fprintf(stderr,"age %d start [%a,%a] -> +%d\n",i,v.l,v.h,2*i);
    }
    printf("id,floor,age,q,vy_after,vy0_min,vy0_max");
    for(auto m:{"exact","up","down"})for(auto n:{"snap_fail","early","no_drop","open","drop_upper"})
        printf(",%s_%s",m,n);
    puts(",up_min_magnitude,down_min_magnitude,full_updates,landing_q,scheduled_vy_min,scheduled_vy_max,scheduled_snap_fail,scheduled_early,scheduled_no_drop,scheduled_open,scheduled_drop_upper");
    int timed=0;
    int openings[3]={},refined[2]={};
    for(int j=0;j<41;j++)for(int q=1;q<=4;q++){
        Goal g=rows[j];assert(g.age>=1&&g.age<=3);
        I v=exact(g.age);
        printf("%d,%d,%d,%d,%d,%.9g,%.9g",j+1,g.f,g.age,q,2*g.age,v.l,v.h);
        int i=0;
        for(I range:{v,I(0,4.f*g.age),I(-75,0)}){
            auto r=sweep(g,q,range);
            openings[i++]+=r.n[Open]>0;
            r.print();
        }
        for(bool up:{true,false}){
            float vmin;
            putchar(',');
            if(lift::nearest(g,q,up,0,up?4.f*g.age:75.f,vmin)){
                printf("%.9g",vmin);refined[up?0:1]++;
            }
        }
        auto t=plans[j];
        I range=compatible(g,t);
        printf(",%d,%d,%.9g,%.9g",t.n,t.q,range.l,range.h);
        auto check=sweep(g,q,range,32);
        timed+=check.n[Open]>0;
        check.print();
        puts("");
    }
    fprintf(stderr,"scheduled %d\n",timed);
    fprintf(stderr,"refined nonnegative %d nonpositive %d\n",refined[0],refined[1]);
    fprintf(stderr,"of 164, exact %d relaxed ascent %d relaxed descent %d\n",
            openings[0],openings[1],openings[2]);
    assert(!openings[0]);
}
