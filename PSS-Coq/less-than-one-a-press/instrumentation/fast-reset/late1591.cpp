// Ordinary positive aligned approach on 1597. No-argument mode checks
// delayed-contact conditions and the exact previous edge target. With a
// count argument, sample that many variable-length full-stick trials from
// the JP supplied start. These are relative trig bins, not raw pads.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use checked assertions and ordinary binary32 arithmetic."
#endif
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main old_main
#include "lowpoll.cpp"
#undef main
#pragma GCC diagnostic pop
namespace late {
using K=tuple<int,int,int,int>;
struct Stats{
    map<K,pair<int,int>> rows;
    mt19937 gen{2710};
    void attempt(){
        M p{4868.5f,-345.547089f,5743.5f,320.110046f,27200,1597};
        int n=0;
        auto next=[&](){n++;return s16(gen()&65520);};
        for(int i=1;i<=5&&n<22&&p.z>=4525;i++){
            Entry e{};e.x=p.x;e.z=p.z;
            wall(e.x,p.y+60,e.z,50,0,e.prior);wall(e.x,p.y+30,e.z,24,0,e.prior);
            float h;e.input=p;e.input.f=floorAt(e.x,p.y,e.z,h);
            assert(e.input.f&&p.y+160.f<ceiling(e.x,e.z,h));
            Contacts c;Exit launch;
            if(!roll(e,slide303(e.input,next(),1),c,launch))return;
            Air flight{launch.end};
            while(n<26&&flight.m.z>=4525){
                int r=flight.test(next());p=flight.m;
                if(r==1||r==2)continue;
                if(r!=-3)return;
                auto &count=rows[{i,flight.bounce,flight.t,p.f}];
                count.first++;count.second+=(p.s>=300);
                if(p.f!=1597)return;
                break;
            }
            if(flight.m.z<4525)return;
        }
    }
    void show(){
        for(auto [key,t]:rows){
            auto [stage,bounce,land,floor]=key;
            printf("launch %d bounce %d land %d floor %d count %d fast %d\n",
                stage,bounce,land,floor,t.first,t.second);
        }
    }
};
}
// If an air update goes all four quarters without contact, can the next
// contact be on the road? Bound the last prior support in the outer strip,
// allow residual upward travel of two, and work back from the terminal
// quarter. Test the original queried X/Z after no horizontal correction
// in that quarter. Earlier motion can include corrections consistent with
// the net distance bound.
namespace crossing{
using namespace std;
struct Range {
    float l,h;
    Range operator-(Range a)const{return {l-a.h,h-a.l};}
    Range operator+(Range a)const{return {l+a.l,h+a.h};}
    Range operator*(float b)const{return b<0?Range{h*b,l*b}:Range{l*b,h*b};}
};
bool wallRequired(int x,int z,float ymin,float ymax){
    Range X{float(x),nextafterf(x+1,-INFINITY)},Z{float(z),nextafterf(z+1,-INFINITY)};
    Range Y{ymin+30,ymax+30};
    for(auto p:grid[box(x,z)].w){
        const Tri& t=*p;
        if(Y.l<t.low||Y.h>t.high)continue;
        Range d=X*t.x+Y*t.y+Z*t.z+Range{t.o,t.o};
        if(d.l< -50.f||d.h>=49.f)continue;
        Range u=t.proj?Z*(-1):X;
        bool must=true;
        for(int j=0;j<3;j++){
            Range v=(Range{t.h[j],t.h[j]}-Y)*t.du[j]-(Range{t.u[j],t.u[j]}-u)*t.dh[j];
            if(t.pos?v.h>0:v.l<0)must=false;
        }
        if(must)return true;
    }
    return false;
}
int outer(int z){return z>5215 ? 5191+(5215-z)*331/533 : 5191+((5215-z)*189+689)/690;}
float peak[6200];
// Could a last horizontal wall contact (including sequential hits)
// itself return Mario to one of these landing cells? Grant every
// possible starting position of the query, then both radii separately.
void pushes(){
    int n=0,unresolved=0;
    auto hit=[](Step p){
        return lowpoll::reaches(p,30,50)||lowpoll::reaches(p,150,50)||
               lowpoll::reaches(p,30,24)||lowpoll::reaches(p,60,50);
    };
    for(int i=5191;i<=5317;i+=16)for(int j=5025;j<=5228;j+=16){
        vector<Step> tile;
        I height(1e6,-1e6);
        for(int x=i;x<=min(5317,i+15);x++)for(int z=j;z<=min(5228,j+15);z++){
            I h(1e6,-1e6);
            for(int f:{1591,1592})if(ts[f].contains(x,z))h=hull(h,ts[f].floor(x,z));
            if(h.l>h.h)continue;
            height=hull(height,h);
            tile.push_back({{float(x),float(x+1)},h+I(-79.03f,0),{float(z),float(z+1)}});
        }
        n+=int(tile.size());
        if(!tile.empty()&&hit({{float(i),float(i+16)},height+I(-79.03f,0),{float(j),float(j+16)}}))
            for(auto cell:tile)if(hit(cell))unresolved++;
    }
    printf("landing cells %d possible last air/body push %d\n",n,unresolved);
    assert(n==20602);
}
void scan(int minZ,int maxX,int maxZ,int boxCase){
    fill_n(peak,6200,-1e6f);
    for(int z=5748;z>=4525;z--){
        peak[z]=peak[z+1];
        for(int x=outer(z);x<=outer(z)+56;x++){
            for(int f:{1597,1591,1592})if(ts[f].contains(x,z))peak[z]=max(peak[z],ts[f].floor(x,z));
        }
    }
    int count=0,skipped=0,stopped=0,wall=0,open=0;
    int initial=-1,last=-1,size=0;
    auto report=[&](){if(size)printf("open z %d..%d (%d)\n",initial,last,size);};
    for(int z=boxCase==1?5025:boxCase==2?5266:4525;z<=(boxCase==1?5228:5748);z++)
    for(int x=boxCase==1?5191:outer(z);x<=(boxCase==1?5317:boxCase==2?5193:5550);x++){
        float h=1e6f;
        for(int f:{1591,1592,1597}){
            if(boxCase==1 && f==1597)continue;
            if(ts[f].contains(x,z))h=min(h,ts[f].floor(x,z));
        }
        if(h==1e6f)continue;
        count++;
        float ymax=peak[z+5*minZ]+2.01f;
        if(int(ymax)<h-78){skipped++;continue;}
        if(wallRequired(x,z,ceilf(h-78)-1.f,ymax)){wall++;continue;}
        bool sure=true;
        for(int v=z+minZ;v<=z+maxZ;v++){
            for(int u=x-maxX;u<=x;u++){
                float y;
                int prev=floorAt(u,ymax,v,y);
                if((prev!=1591&&prev!=1592&&prev!=1597)||y<ymax||y>h){
                    sure=false;break;
                }
            }
            if(!sure)break;
        }
        if(sure){stopped++;continue;}
        if(z>last+1){report();initial=z;size=0;}
        last=z;size++;open++;
    }
    report();
    printf("box %d minZ %d maxX %d maxZ %d total %d skipped %d wall %d previous %d open %d\n",boxCase,minZ,maxX,maxZ,count,skipped,wall,stopped,open);
    if(boxCase==1)assert(count==20602 && !open);
    if(boxCase==2)assert(count==68249 && !open);
}
}
namespace inverse1591 {
constexpr float sx=5193.53759765625f,sz=5208.28125f,speed=311.17169189453125f;
constexpr int yaw=29456;
I shift(I a,float velocity){
    return (a-velocity*.25f)+I(-.001f,.001f);
}
// A whole extra air update costs four more quarters. Even across
// the entire width of the earlier road, what is the nearest support
// too low for the *penultimate* quarter not to land? Grant +2.01 total
// height gain (includes an immediate first rebound with outgoing +2).
void delayed(int z,int net,float incoming,float prev){
    float peak=-1e6;
    int cutoff=5749;
    float upper=-1e6;
    for(int j=5748;j>=z;j--){
        for(int i=4860;i<=5944;i++)
            for(int f:{1597,1591,1592})if(ts[f].contains(i,j))
                peak=max(peak,ts[f].floor(i,j));
        if(j==z+net)upper=peak;
        if(peak+2.01f<=prev)cutoff=j;
    }
    // A descending final query necessarily eligible on the previous
    // cell too. This rules out just passing underneath the earlier road.
    assert(incoming>=prev&&upper+2.01f<=prev&&cutoff<=z+net);
    printf("delayed z%d net >=%d support Y <=%.6f vs earlier floor %.6f; sufficient net >=%d\n",
           z,net,upper,prev,cutoff-z);
}
void back(){
    // First movement after a bounce. No position change except the
    // regular aligned air motion. Each inverse axis gains more than a
    // binary32 ulp. A bounce from a live 1597 snap has vertical speed +2
    // on the ordinary schedule. Quarter 2 through 4 would land earlier.
    I xs[5]={sx,0,0,0,0},zs[5]={sz,0,0,0,0};
    for(int k=1;k<=4;k++){
        xs[k]=shift(xs[k-1],speed*sn(yaw));zs[k]=shift(zs[k-1],speed*cs(yaw));
        int x=int(xs[k].l),z=int(zs[k].l);assert(int(xs[k].h)==x&&int(zs[k].h)==z);
        assert(ts[1597].contains(x,z));
        float y=ts[1597].floor(x,z),h;
        assert(floorAt(x,y,z,h)==1597&&h==y);
        float y1=y+.5f;
        int first=floorAt(xs[k-1].l,y1,zs[k-1].l,h);
        assert(first==(k==1?1591:1597)&&y1<=h);
        assert(floorAt(xs[k-1].l,y+9.375f,zs[k-1].l,h)==first&&y+9.375f<=h);
        printf("inverse q%d at %d %d floor 1597 Y %.6f first quarter lands %d\n",k,x,z,y,first);
        // Also ask whether an air-wall or pre-action body displacement
        // could have this final X/Z around any eligible landing Y.
        Step dest{xs[k-1],{h-79.03f,h},zs[k-1]};
        printf("wall q%d air %d %d body %d %d\n",k,
               lowpoll::reaches(dest,30,50),lowpoll::reaches(dest,150,50),
               lowpoll::reaches(dest,30,24),lowpoll::reaches(dest,60,50));
    }
    // If the preceding 1597 bounce came on its first air update, can
    // its launch be an ordinary departure? Allow all possible yaw and
    // speed changes on the subsequent aligned air update independently.
    I vx{1e6,-1e6},vz=vx;
    for(int a=yaw-513;a<=yaw+513;a++){
        I sp{speed-.16f,speed+2.86f};
        vx=hull(vx,sp*sn(a));vz=hull(vz,sp*cs(a));
    }
    I x=xs[1],z=zs[1];
    float y1=ts[1597].floor(int(x.l),int(z.l));
    delayed(int(sz),325,ts[1591].floor(int(sx),int(sz)),y1);
    for(int q=0;q<=4;q++){
        if(q){
            x=x-vx*.25f+I(-.001f,.001f);
            z=z-vz*.25f+I(-.001f,.001f);
        }
        float minH=1e6f,maxH=-1e6f;
        for(int i=int(x.l);i<=int(x.h);i++)for(int j=int(z.l);j<=int(z.h);j++){
            assert(ts[1597].contains(i,j));
            float h,ht=ts[1597].floor(i,j);
            // Any initial height able to bounce here at vy=0 accepts
            // this earlier 1597 cell too. A launch needed a >100 drop.
            assert(ht<=y1&&y1<=ht+100.f);
            assert(floorAt(i,ceilf(y1-78),j,h)==1597&&h==ht);
            assert(floorAt(i,y1,j,h)==1597&&h==ht);
            minH=min(minH,h);maxH=max(maxH,h);
        }
        if(q==1)delayed(int(zs[1].l),290,y1,minH);
        Step d{x,{y1-79.03f,y1},z};
        printf("prior q%d air %d %d body %d %d\n",q,
               lowpoll::reaches(d,30,50),lowpoll::reaches(d,150,50),
               lowpoll::reaches(d,30,24),lowpoll::reaches(d,60,50));
        printf("inverse prior q%d x[%d,%d] z[%d,%d] Y[%.6f,%.6f]\n",
            q,int(x.l),int(x.h),int(z.l),int(z.h),minH,maxH);
    }
}
}
int main(int argc,char**argv){
    setup();indexCeilings();
    if(argc==2&&string(argv[1])=="walls"){crossing::pushes();return 0;}
    if(argc==2){
        late::Stats out;
        for(int i=0;i<atoi(argv[1]);i++)out.attempt();
        out.show();return 0;
    }
    assert(argc==1);
    inverse1591::back();
    crossing::scan(50,58,84,1);
    crossing::scan(58,58,84,2);
    crossing::scan(58,58,84,0);
}
