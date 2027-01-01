// Two ordinary rebounds before 1033. A fresh ground departure separates
// them. Intersect outer covers at the second bounce, preserving timing,
// triangle and contact tile. No gameplay state is created.
#define RAIL1033_EDGE_LIBRARY
#include "rail1033_edge.cpp"
namespace chain1033 {
using namespace launch1585;
constexpr int horizon=30;
int startYaw=-4196,endYaw=-4196;
Step origin={{1372,2073},{-2116,-1913},{-4080,-2444}};

struct Layer{
    map<int,Step> floors;
    Step cover=late::none;
    void add(int id,Step p){
        if(!valid(p))return;
        unite(cover,p);
        unite(floors.emplace(id,late::none).first->second,p);
    }
};
struct Axis{
    // Grid strips, including both truncated boundaries. A query can
    // apply every listed wall correction, even mutually exclusive ones.
    static constexpr int lo=-6400,bin=128,H=120;
    float delta[H][dim][2]={};
    bool z;
    void init(bool useZ){
        z=useZ;
        for(int a=0;a<dim;a++)for(int b=0;b<dim;b++){
            const auto &w=grid[a+dim*b].w;
            assert(w.size()<128);
            for(int h=0;h<H;h++){
                double s[2]={};
                for(auto t:w)if(t->high>=lo+h*bin&&t->low<=lo+(h+1)*bin){
                    double u=z?t->z:t->x;
                    s[u>0]+=fabs(u)+.00005;
                }
                for(int k=0;k<2;k++){
                    auto &d=delta[h][z?b:a][k];d=max(d,float(s[k]+.00001));
                }
            }
        }
    }
    I query(I v,I y,int r,bool inv){
        int l=int(floor((double(y.l)-lo)/bin)),h=int(floor((double(y.h)-lo)/bin));
        if(l<0||h>=H)return {-8192,8192};
        I out=v;
        for(int j=0;j<dim;j++){
            float a=(j<<bits)-8193,b=a+129;
            if(!inv&&(v.l>b||v.h<a))continue;
            float left=0,right=0;
            for(int i=l;i<=h;i++){
                left=max(left,delta[i][j][0]);right=max(right,delta[i][j][1]);
            }
            I push(-2*r*left-.2f,2*r*right+.2f);
            I q=inv?clip(v-push,{a,b}):clip(v,{a,b})+push;
            if(q.l<=q.h)out=hull(out,q);
        }
        return out;
    }
} ax,az;

// Index potentially effective wall responses by height. Enclose a
// 32 x 32 x 32 block in one box per ordered list of contacts. Even
// compulsory pushes may be skipped. No response is reused at a
// different height band, radius or position.
struct Patch{I x,z,afterX,afterZ,dx,dz;};
constexpr int ymin=-3584,nb=96;
vector<Patch> indexWall[2][nb];
void buildIndex(){
    alt::indexBlocks();
    for(int b=0;b<nb;b++){
        float l=ymin+b*32;
        for(auto &c:alt::candidates){
            if(c.y1<l||c.y0>l+32)continue;
            auto &s=c.wall;
            for(int a=0;a<4;a++)for(int j=0;j<4;j++){
                I x(s.x.l+32*a,s.x.l+32*a+33);
                I z(s.z.l+32*j,s.z.l+32*j+33);
                assert(x.h<=s.x.h&&z.h<=s.z.h);
                if(a==3)assert(x.h==s.x.h);
                if(j==3)assert(z.h==s.z.h);
                for(int k=0;k<2;k++){
                    twin::Side p[128];bool clear=true;
                    int n=twin::hits({x,{l,l+32},z},k?50:24,*s.walls,
                        {{-30000,30000},0,{-30000,30000}},p,clear);
                    if(n){
                        I X=0,Z=0;
                        for(auto w:*s.walls)if(w->high>=l&&w->low<=l+32){
                            I d=x*w->x+I(l,l+32)*w->y+z*w->z+w->o;
                            float r=k?50:24;
                            if(d.l>r||d.h< -r)continue;
                            d=I(0,r-max(-r,d.l));
                            X=X+d*w->x+I(-.002f,.002f);
                            Z=Z+d*w->z+I(-.002f,.002f);
                        }
                        if(n<0)indexWall[k][b].push_back({x,z,x+X,z+Z,X,Z});
                        for(int i=0;i<n;i++)
                            indexWall[k][b].push_back({x,z,p[i].x,p[i].z,X,Z});
                    }
                }
            }
        }
    }
}
void walls(Step &p,int up,int r,bool inv){
    int l=int(floor((double(p.y.l+up)-ymin)/32)),h=int(floor((double(p.y.h+up)-ymin)/32));
    if(l<0||h>=nb){
        p.x=ax.query(p.x,p.y+up,r,inv);
        p.z=az.query(p.z,p.y+up,r,inv);
    }else{
        Step before=p;
        for(int j=l;j<=h;j++)for(auto &a:indexWall[r==50][j]){
            if(inv){
                if(before.x.meets(a.afterX)&&before.z.meets(a.afterZ)){
                    p.x=hull(p.x,clip(a.x,before.x-a.dx));p.z=hull(p.z,clip(a.z,before.z-a.dz));
                }
            }else if(before.x.meets(a.x)&&before.z.meets(a.z)){
                p.x=hull(p.x,clip(a.afterX,before.x+a.dx));p.z=hull(p.z,clip(a.afterZ,before.z+a.dz));
            }
        }
        p.x=clip(p.x,ax.query(before.x,before.y+up,r,inv));
        p.z=clip(p.z,az.query(before.z,before.y+up,r,inv));
    }
    crop(p);
}
void body(Step &p){
    walls(p,60,50,false);walls(p,30,24,false);
}
vector<Tile> flat,live;
void contact(Step p,Layer &layer,bool bounce){
    p.y=p.y+I(-1,81);
    for(auto &t:bounce?flat:live){
        if(!p.y.meets(t.b.y)||!p.z.meets(t.b.z))continue;
        layer.add(t.id,launch1585::cut(p,t.b));
    }
}
constexpr int need=300500;
struct Move{I x=0,z=0;};
Move delta[2][61];
void turns(){
    // Up to 60 air movements at +.16 apiece and one ordinary
    // relaunch with <=10.5 further gain give >280 throughout.
    assert(need-60*160-10500>=280000);
    for(int g=0;g<=1;g++)for(int i=1;i<=60;i++){
        int k=512*(1+g)+513*i;
        float limit=startYaw==-9716?(g?318.f:303.f):440.f;
        auto d=twin::step(0,{280,limit},startYaw-k,endYaw+k);
        delta[g][i]={d.x,d.z};
    }
}
void flow(Step &p,int i,int g,float dy,Layer &out,bool bounce){
    body(p);
    for(int q=0;q<4;q++){
        p.x=p.x+delta[g][i].x;p.z=p.z+delta[g][i].z;
        p.y=p.y+dy+I(-.002f,.002f);
        walls(p,150,50,false);walls(p,30,50,false);
        if(!valid(p))return;
        contact(p,out,bounce);
    }
}
constexpr int H=horizon;
int grade[H+1]={};
Layer first[H+1],land[H+1],second[H+1][H+1];
vector<Step> drop(H+1,late::none);
// Broad hull strictly enclosing the 105,170 archived departure
// projections in rail1033_bounce.txt. No new availability claim.
void forward(const vector<Step> &parts){
    for(Step p:parts)for(int f=1;f<H&&valid(p);f++){
        flow(p,f,0,-min(18.75f,float(f-1)),first[f],true);
    }
    for(int f=1;f<H;f++){
        Step b=first[f].cover;
        for(int n=1;n<=H-f&&valid(b);n++)
            flow(b,f+n,0,max(-18.75f,min(9.375f,.5f*f)-(n-1)),land[f+n],false);
    }
    for(int t=2;t<=H;t++){
        drop[t]=late::none;
        Step a=land[t].cover;
        if(!valid(a))continue;
        body(a);
        // A body push may change the slope. Grant every floor in each
        // candidate column group, including surfaces hidden below others.
        for(int ix=cell(int(a.x.l));ix<=cell(int(a.x.h));ix++)
        for(int iz=cell(int(a.z.l));iz<=cell(int(a.z.h));iz++)
        for(auto u:grid[ix+dim*iz].f){
            if(u->low>a.y.h+81)continue;
            int gain=250+ground1033::milli(10.f*sqrtf(u->x*u->x+u->z*u->z));
            grade[t]=max(grade[t],gain);
        }
        assert(grade[t]<=10500);
        if(!grade[t])continue;
        // Airborne butt slide writes its vector along the facing before
        // landing. Give the rotation .051, the new slope its full force
        // and the positive loss factor any value through 1.
        float c=1;
        for(int v=(startYaw-512-513*t)&~15;v<=endYaw+512+513*t;v+=16)c=min(c,cs(v));
        float minZ=c>.11f?-.01f:-111.f;
        for(int q=1;q<=4&&valid(a);q++){
            // Grounded component <=440, normal <=1, plus rounding.
            a.x=a.x+I(-111,111);a.z=a.z+I(minZ,111);
            walls(a,30,24,false);walls(a,60,50,false);
            if(!valid(a))break;
            unite(drop[t],a);
            a.y=a.y+I(-101,81);
            Step floors=late::none;
            for(auto &tile:live)if(tile.b.y.meets(a.y)&&tile.b.z.meets(a.z)){
                Step c=launch1585::cut(a,tile.b);
                if(valid(c))unite(floors,c);
            }
            a=floors;
        }
        a=drop[t];
        for(int f=1;f<H&&valid(a);f++)
            flow(a,t+f,1,-min(18.75f,float(f-1)),second[t][f],true);
    }
}

struct Target{
    const char *name;
    Step box;
    I speed;
    int lo,hi;
};
// A yaw at movement i of the second episode has to fit both turns.
// Bound the most negative Z movement even when the angles in adjacent
// quarters are allowed to vary independently inside that intersection.
struct Passage{
    struct Push {float out,raw,shift;};
    vector<Push> patches[2][nb];
    double vz[61][31];
    void setup(Target target){
        for(int i=0;i<nb;i++)for(int k=0;k<2;k++){
            for(auto &a:indexWall[k][i])if(a.dz.l<0){
                patches[k][i].push_back({max(a.afterZ.l,a.z.l+a.dz.l)-.01f,a.z.h,-a.dz.l+.01f});
            }
        }
        // Query from the output side. Once out > z no later patch
        // can improve the answer, and a dominated response can be removed.
        for(auto &byHeight:patches)for(auto &cells:byHeight){
            sort(cells.begin(),cells.end(),[](Push a,Push b){return a.out<b.out;});
            vector<Push> keep;
            for(auto a:cells){
                bool redundant=false;
                for(auto b:keep)if(b.raw>=a.raw&&b.shift>=a.shift){redundant=true;break;}
                if(!redundant)keep.push_back(a);
            }
            cells.swap(keep);
        }
        for(int i=1;i<=60;i++)for(int r=0;r<H;r++){
            int l=max(startYaw-1024-513*i,target.lo-513*r);
            int h=min(endYaw+1024+513*i,target.hi+513*r);
            double d=1e9;
            for(int a=l&~15;a<=h;a+=16){
                double c=cs(a);
                d=min(d,c*(c<0?min(startYaw==-9716?318.:440.,double(target.speed.h)+2.86*r):target.speed.l-.16*r)/4.-.01);
            }
            vz[i][r]=d;
        }
    }
    double reverse(double z,I y,int up,int radius){
        int l=int(floor((double(y.l+up)-ymin)/32)),h=int(floor((double(y.h+up)-ymin)/32));
        if(l<0||h>=nb)return 1e6;
        double result=z;
        for(int i=l;i<=h;i++)for(auto a:patches[radius==50][i]){
            if(a.out>z)break;
            if(a.raw>result)result=max(result,min(z+a.shift,double(a.raw)));
        }
        return result;
    }
    double ceiling(Target target,int t,int f,int n,int q){
        double z=target.box.z.h;I y=target.box.y+I(-81,1);
        assert(65536-abs(endYaw-target.lo)>513*(t+n+f)+1024);
        for(int r=0;r<n;r++){
            double d=vz[t+f+n-r][r];
            if(d>1e6)return -1e6;
            float dy=max(-18.75f,min(9.375f,.5f*f)-(n-1-r));
            for(int j=1;j<=(r?4:q);j++){
                z=reverse(reverse(z,y,30,50),y,150,50)-d;
                y=y-dy+I(-.002f,.002f);
            }
            z=reverse(reverse(z,y,30,24),y,60,50);
        }
        return z;
    }
};
bool eligible(int t,int f,int n,Target a) {
    int moves=t+n+f,k=max(0,startYaw-a.hi-1024);
    if(k>513*moves)return false;
    // Second (nearby) family has a checked first-launch ceiling.
    // Grant the largest intermediate slope allowance for this time.
    if(startYaw==-9716){
        int maximum=297616+grade[t]+ground1033::boost(moves,k)-1347*moves;
        if(maximum<(a.lo==-13872?301079:300500))return false;
    }
    return true;
}
FILE *boxes=nullptr;
void inverse(Target target){
    Passage zcheck;zcheck.setup(target);
    int meet=0; map<int,set<pair<int,int>>> candidates;
    Move back[H];int count=0,overlap=0,admit=0;
    set<int> floors;
    for(int i=0;i<H;i++){
        I v=target.speed;
        if(startYaw==-9716)v.h=min(v.h,318.f);
        auto d=twin::step(i,v,target.lo,target.hi);
        back[i]={d.x,d.z};
    }
    map<int,Layer> visits;
    map<int,set<int>> times;
    map<tuple<int,int,int,int>,Step> grouped;
    printf("\n%s\n",target.name);
    for(int f=1;f<H;f++)for(int n=1;n<=H-f;n++)for(int q=1;q<=4;q++){
        count++;
        auto p=target.box;
        p.y=p.y+I(-81,1);
        for(int r=0;r<n&&valid(p);r++){
            float dy=max(-18.75f,min(9.375f,.5f*f)-(n-1-r));
            for(int j=0;j<(r?4:q)&&valid(p);j++){
                walls(p,30,50,true);walls(p,150,50,true);
                p.x=p.x-back[r].x;p.z=p.z-back[r].z;
                p.y=p.y-dy+I(-.002f,.002f);
                crop(p);
            }
            if(valid(p)){walls(p,30,24,true);walls(p,60,50,true);}
        }
        if(!valid(p))continue;
        bool found=false,initial=false,joined=false;
        double cap[H+1]={};bool computed[H+1]={},allow[H+1]={};
        for(int t=2;t<=H;t++)allow[t]=eligible(t,f,n,target);
        for(auto &tile:flat){
            if(!p.y.meets(tile.b.y)||!p.z.meets(tile.b.z))continue;
            Step u=launch1585::cut(p,tile.b);if(!valid(u))continue;
            found=true;
            for(int t=2;t<=H;t++){
                if(!allow[t])continue;
                auto &m=second[t][f].floors;
                auto it=m.find(tile.id);
                if(it==m.end())continue;
                auto v=launch1585::cut(u,it->second);
                if(!valid(v))continue;
                initial=true;
                if(!computed[t]){
                    cap[t]=zcheck.ceiling(target,t,f,n,q);
                    computed[t]=true;
                }
                if(v.z.l>cap[t])continue;
                v.z.h=min(v.z.h,float(cap[t]+.01));
                visits[f].add(tile.id,v);
                auto ix=make_tuple(t,f,n,tile.id);
                unite(grouped.try_emplace(ix,late::none).first->second,v);
                candidates[t].insert({f,n});
                times[f].insert(t);
                floors.insert(tile.id);joined=true;
            }
        }
        overlap+=found;meet+=initial;admit+=joined;
    }
    printf("Schedules %d backward flat %d meet %d joint yaw %d floors %zu\n",count,overlap,meet,admit,floors.size());
    if(FILE *out=boxes){
        for(auto &[ix,p]:grouped){
            auto [t,f,n,id]=ix;
            int yawLo=max(startYaw-1024-513*(t+f),target.lo-513*n);
            int yawHi=min(endYaw+1024+513*(t+f),target.hi+513*n);
            fprintf(out,"%s,%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g,%d,%d,%.6f,%.6f\n",
                target.name,t,f,n,id,p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h,yawLo,yawHi,
                target.speed.l-.16*n-.005,min(startYaw==-9716?297.617+.001*grade[t]+.16*(t+f):440.,target.speed.h+2.86*n+.005));
        }
    }
    printf("Timing and floor rows %zu\n",grouped.size());
    for(auto &[t,c]:candidates){
        printf("T %d, second episode lengths",t);
        set<int> length;for(auto [f,n]:c)length.insert(f+n);
        for(auto n:length)printf(" %d",n);
        puts("");
    }
    for(auto &[f,r]:visits){
        printf("B2 at %d, first durations",f);for(int i:times[f])printf(" %d",i);
        printf(", floors");for(auto &[id,s]:r.floors)printf(" %d",id);r.cover.show();puts("");
    }
}
void run(bool near){
    if(near){
        startYaw=-9716;endYaw=-9581;
        origin={{1330,1623},{-2239,-2221},{-5034,-4886}};
    }
    printf("Initial facings %d to %d",startYaw,endYaw);origin.show();puts("");
    edge1033::prepare();
    for(auto t:tiles){
        live.push_back(t);
        if(ts[t.id].y>=.9848077f)flat.push_back(t);
    }
    buildIndex();ax.init(false);az.init(true);turns();
    vector<Step> parts={origin};
    if(!near){
        // Reproduce with rail1033_bounce partitions. Group by maximum
        // launch Y to keep high starts separate from starts farther south.
        parts={
            {{1442,1708},{-2116,-2098},{-4080,-3957}},
            {{1442,1614},{-2107,-2094},{-4029,-3956}},
            {{1413,1930},{-2091,-2066},{-3909,-3703}},
            {{1413,1970},{-2091,-2061},{-3886,-3674}},
            {{1414,1920},{-2071,-2034},{-3727,-3449}},
            {{1415,2011},{-2059,-2026},{-3629,-3395}},
            {{1416,2073},{-2035,-2002},{-3443,-3205}},
            {{1417,1964},{-2023,-1990},{-3357,-3116}},
            {{1418,1837},{-1998,-1969},{-3154,-2935}},
            {{1418,1839},{-1994,-1953},{-3117,-2738}},
            {{1372,1611},{-1958,-1920},{-2849,-2493}},
            {{1372,1724},{-1962,-1913},{-2879,-2444}}
        };
    }
    forward(parts);
    for(int i=1;i<=H;i++){
        if(valid(first[i].cover)){printf("B1 %d, floors %zu",i,first[i].floors.size());first[i].cover.show();puts("");}
        if(valid(land[i].cover)){printf("L %d, floors %zu, grade <= %d milli",i,land[i].floors.size(),grade[i]);land[i].cover.show();puts("");}
    }
    inverse({"Measured band",{{691.1456298828125f,691.2503662109375f},-2347.314453125f,
        {-5777.91162109375f,-5777.8544921875f}},{301.07996f,301.11005f},-13872,-13857});
    Step rail=late::none;for(auto &t:live)if(t.id==1033)unite(rail,t.b);
    assert(valid(rail));
    inverse({"Full rail",rail,{300.5f,440.f},-14322,-13298});
}
}
#ifndef RAIL1033_CHAIN_LIBRARY
int main(int argc,char **argv){
    if((argc!=2&&argc!=3)||(string(argv[1])!="far"&&string(argv[1])!="near"))return 2;
    if(argc==3){
        auto &out=chain1033::boxes;
        out=fopen(argv[2],"wx");
        if(!out)return 3;
        fputs("target,t,f,n,floor,xmin,xmax,ymin,ymax,zmin,zmax,yaw_min,yaw_max,speed_min,speed_max\n",out);
    }
    chain1033::run(string(argv[1])=="near");
    if(chain1033::boxes&&fclose(chain1033::boxes)!=0)return 4;
}
#endif
