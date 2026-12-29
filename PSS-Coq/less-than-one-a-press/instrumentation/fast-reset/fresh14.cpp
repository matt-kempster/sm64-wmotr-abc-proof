// Fresh butt-slide launch from a supplied landing on an elevated triangle.
// Compare actual calculator contacts with the pin_feed_inverse timing boxes.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"

#define PIN_TURN_GEOMETRY_LIBRARY
#include "pin_turn_geometry.cpp"
// First movement after rebound. An integer-cell check for a forced
// second landing. Over-approximate all possible wall pushes in order.
void pushBox(Step &p,float up,float radius){
    const auto x=p.x,y=p.y+up,z=p.z;
    I outX=x,outZ=z;
    for(int ix=cell(int(x.l));ix<=cell(int(x.h));ix++)
    for(int iz=cell(int(z.l));iz<=cell(int(z.h));iz++){
        auto crop=[](I orig,int cell){
            float lo=(cell<<bits)-8192;
            return I(max(orig.l,lo-1),min(orig.h,lo+(1<<bits)));
        };
        I x=crop(p.x,ix),z=crop(p.z,iz),xx=x,zz=z;
        for(auto t:grid[ix+dim*iz].w){
            if(y.l>t->high||y.h<t->low)continue;
            I d=x*t->x+y*t->y+z*t->z+t->o;
            if(d.l>radius||d.h< -radius)continue;
            I u=t->proj?z*(-1):x;
            bool skip=false;
            for(int j=0;j<3;j++){
                I side=(t->h[j]-y)*t->du[j]-(t->u[j]-u)*t->dh[j];
                if(!t->pos)side=side*(-1);
                if(side.l>0)skip=true;
            }
            if(skip)continue;
            I push(0,radius-max(-radius,d.l));
            xx=xx+push*t->x;zz=zz+push*t->z;
        }
        outX=hull(outX,xx);outZ=hull(outZ,zz);
    }
    p.x=outX;p.z=outZ;
}
bool mustLand(Air m){
    auto [x,y,z,s,a,f]=m.m;float h;
    wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
    for(int yaw=(a-512)&~15;yaw<=a+512;yaw+=16){
        Step p{x,y,z};
        I vel(s-2.86f,s+.16f);
        bool hit=false;
        for(int q=0;q<4;q++){
            p.x=p.x+vel*sn(yaw)*.25f;
            p.y=p.y+m.vy*.25f;
            p.z=p.z+vel*cs(yaw)*.25f;
            pushBox(p,150,50);pushBox(p,30,50);
            if(p.x.w()>300||p.z.w()>300)return false;
            bool all=true;
            for(int u=int(p.x.l);u<=int(p.x.h)&&all;u++)
            for(int v=int(p.z.l);v<=int(p.z.h);v++){
                int floor=floorAt(u,p.y.l,v,h);
                if(!floor||h<p.y.h||max(h,p.y.h)+160.f>=ceiling(u,v,h)){all=false;break;}
            }
            if(all){hit=true;break;}
        }
        if(!hit)return false;
    }
    return true;
}
struct Box {
    int age,n,q;
    float xl,xh,yl,yh,zl,zh;
    int id;
    bool aligned;
};
static vector<Box> windows[21][2048];
void load(const char *file,bool aligned){
    ifstream in(file);assert(in);
    string line;int rows=0;
    while(getline(in,line)){
        Box b{};b.aligned=aligned;int off;
        if(sscanf(line.c_str(),"i%d n%d q%d x[%f,%f] y[%f,%f] z[%f,%f]%n",
           &b.age,&b.n,&b.q,&b.xl,&b.xh,&b.yl,&b.yh,&b.zl,&b.zh,&off)!=9)continue;
        assert(b.age==20||b.age<=8);
        istringstream ids(line.substr(off));
        while(ids>>b.id)windows[b.age][b.id].push_back(b);
        rows++;
    }
    assert(rows==(aligned?68:282));
}
// Both endpoint headings constrain each intermediate flight. Include
// every static wall hit, and grant sideways steering for ALL updates
// on the transfer branch even before the air timer could switch.
bool canReach(M a,float vy,Box b){
    int n=b.n+1;
    int lo=b.aligned?-23248:-23600,hi=b.aligned?-23201:-23505;
    Step p{a.x,a.y,a.z};
    float y=a.y;
    for(int k=1;k<=n;k++){
        int prev=n-k;
        int l=max(-512*k,int(s16(lo-a.a))-512*prev), h=min(512*k,int(s16(lo-a.a))+hi-lo+512*prev);
        if(l>h)return false;
        I vx(1e6,-1e6),vz(1e6,-1e6),s(max(a.s-2.86f*k,(b.aligned?290.5f:288.390625f)-.16f*prev),
                                      min(a.s+.16f*k,(b.aligned?292.f:291.5f)+2.86f*prev));
        if(s.l>s.h)return false;
        I side=b.aligned?I(0):prev?I(-10.f,10.f):I(9.5f,10.f);
        for(int ang=(a.a+l)&~15;ang<=a.a+h;ang+=16){
            vx=hull(vx,s*sn(ang)+side*sn(ang+16384));
            vz=hull(vz,s*cs(ang)+side*cs(ang+16384));
        }
        auto clip=[&](){
            for(auto dim:{&p.x,&p.z}){
                dim->l=max(dim->l,-8191.9995f);dim->h=min(dim->h,8191.9995f);
                if(dim->l>dim->h)return false;
            }
            return true;
        };
        auto walls=[&](float up,float radius){
            if(!clip())return false;
            pushBox(p,up,radius);return clip();
        };
        if(!walls(60,50)||!walls(30,24))return false;
        for(int j=0;j<(prev?4:b.q);j++){
            p.x=p.x+vx*.25f;p.z=p.z+vz*.25f;y+=vy*.25f;p.y=I(y);
            if(!walls(150,50)||!walls(30,50))return false;
        }
        vy=max(vy-4.f,-75.f);
    }
    return p.x.meets({1489,1512})&&p.z.meets({-2788,-2765})&&p.y.meets({-1965,-1940});
}
// Reverse an ordinary vy=0 launch into an air rebound on updates 1 to 3.
// Retain every possible wall predecessor, irrespective of heading. Floor
// height at contact bounds the previous unsnapped Y through find_floor.
void pre(Step &p,float up,float radius){
    Step want=p;
    for(auto &b:blocks){
        float margin=1+101*b.walls->size();
        if(want.x.l>b.x.h+margin||want.x.h<b.x.l-margin||
           want.z.l>b.z.h+margin||want.z.h<b.z.l-margin)continue;
        boxes({b.x,want.y+up,b.z},radius,*b.walls,want,p);
    }
}
struct Family {
    int floor,age,x,z,low,high;
    I speed;
};
struct Screen { int drops=0,support=0,north=0; };
Screen inverse(Family f,int radius,int size,M target={}){
    Screen scan;
    for(int q=1;q<=4;q++){
        int active=0,survive=0,supported=0,north=0;set<int> origin;
        Step total{{1e6,-1e6},{1e6,-1e6},{1e6,-1e6}};
        float gap=-1e6;
        set<int> floors;
        for(int bx=f.x-radius;bx<f.x+radius;bx+=size)
        for(int bz=f.z-radius;bz<f.z+radius;bz+=size){
            Step p{{float(bx),float(min(bx+size,f.x+radius))},{1e5,-1e5},
                   {float(bz),float(min(bz+size,f.z+radius))}};
            if(target.f){p.x=I(target.x);p.z=I(target.z);}
            for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
                if(!ts[f.floor].contains(x,z))continue;
                float h=ts[f.floor].floor(x,z);
                p.y=hull(p.y,I(h-79.02f,h+.01f));
            }
            if(p.y.l>p.y.h)continue;
            active++;
            for(int j=f.age;j>=1;j--){
                int k=f.age-j;
                I vx(1e6,-1e6),vz(1e6,-1e6),speed=f.speed+I(-.16f*k,2.86f*k);
                for(int a=((f.low-512*k)&~15);a<=f.high+512*k;a+=16){
                    vx=hull(vx,speed*sn(a));vz=hull(vz,speed*cs(a));
                }
                for(int i=0;i<(k?4:q);i++){
                    pre(p,30,50);pre(p,150,50);
                    p.x=p.x-vx*.25f+I(-.002f,.002f);p.z=p.z-vz*.25f+I(-.002f,.002f);
                    p.y=p.y+float(j-1)+I(-.002f,.002f);
                }
                pre(p,30,24);pre(p,60,50);
            }
            total={hull(total.x,p.x),hull(total.y,p.y),hull(total.z,p.z)};
            bool possible=false;I drop(100000,-100000);
            for(int x=int(p.x.l);x<=int(p.x.h);x++)for(int z=int(p.z.l);z<=int(p.z.h);z++){
                float h0,h1;int id0=floorAt(x,p.y.l,z,h0),id1=floorAt(x,p.y.h,z,h1);
                if(id0==id1){
                    if(!id0)continue;
                    floors.insert(id0);gap=max(gap,p.y.h-h0);
                    if(p.y.h>h0+100.f){possible=true;drop=hull(drop,p.y);}
                    continue;
                }
                for(int y=int(p.y.l);y<=int(p.y.h);y++){
                    float h=-1e6;int id=floorAt(x,y,z,h);
                    if(!id)continue;
                    floors.insert(id);
                    float maxY=min(p.y.h,y<0?float(y):float(y+1));possible|=maxY>h+100.f;
                    if(maxY>h+100.f)drop=hull(drop,I(float(y-1),maxY));
                    gap=max(gap,maxY-h);
                }
            }
            survive+=possible;
            if(possible){
                p.y=drop;pre(p,60,50);pre(p,30,24);
                auto before=p;
                p.x=p.x+I(-130,130);p.z=p.z+I(-130,130);
                p.y=p.y+I(-1,1);
                bool ok=false,aim=false;
                for(int id:supports(p,false)){
                    auto t=&ts[id];
                    for(int x=int(p.x.l);x<=int(p.x.h)&&!aim;x++)
                    for(int z=int(p.z.l);z<=int(p.z.h)&&!aim;z++){
                        if(!t->contains(x,z))continue;
                        float h=t->floor(x,z);if(h<p.y.l||h>p.y.h)continue;
                        ok=true;origin.insert(t->id);
                        // Positive Z here. A launch with nonpositive dz
                        // needs the previous support at or above this Z.
                        if(z+1>=before.z.l)aim=true;
                    }
                }
                supported+=ok;north+=aim;
            }
        }
        if(survive)scan.drops|=1<<(q-1);
        if(supported)scan.support|=1<<(q-1);
        if(north)scan.north|=1<<(q-1);
        if(target.f)continue;
        printf("%d radius%d q%d",f.floor,radius,q);total.show();
        printf(" drop %d/%d gap<=%.4f floor",survive,active,gap);
        for(int id:floors)printf(" %d",id);
        printf(" support%d north%d",supported,north);for(int id:origin)printf(" %d",id);
        puts("");
    }
    return scan;
}
void allContacts(const char *path){
    ifstream in(path);assert(in);
    string line;
    vector<M> points;vector<int> ages;vector<int> repeat;
    map<string,int> by;
    while(getline(in,line)){
        int age;M m{};
        if(sscanf(line.c_str(),"contact %d %d %f %f %f %d",&m.f,&age,&m.x,&m.z,&m.s,&m.a)!=6)continue;
        if(by.count(line)){repeat[by.at(line)]++;continue;}
        by[line]=points.size();
        assert(age>=1&&age<=3&&m.a>=-32768&&m.a<32768);
        points.push_back(m);ages.push_back(age);repeat.push_back(1);
    }
    assert(!points.empty());
    vector<Screen> result(points.size());
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(int i=0;i<int(points.size());i++){
        auto m=points[i];
        result[i]=inverse({m.f,ages[i],int(m.x),int(m.z),m.a,m.a,I(m.s)},1,2,m);
    }
    map<tuple<int,int,bool>,array<int,8>> rows;
    for(int i=0;i<int(points.size());i++){
        auto m=points[i];auto s=result[i];
        auto &r=rows[{m.f,ages[i],m.a>0}];
        int j=0;
        for(int test:{1,s.drops,s.support,s.north}){
            if(test){r[j]++;r[j+4]+=repeat[i];}
            j++;
        }
        // Bound the *raw* slide-vector bearing relative to the facing
        // when the new flight starts. 8192 is a 45 degree allowance.
        // Turn the facing up to 512 per air update in either direction.
        // Scan across the signed wrap by taking the trig table modulo 65536.
        if(s.support){
            int band=8192+ages[i]*512;
            for(int a=(m.a-band)&~15;a<=m.a+band;a+=16)assert(cs(a)<0.f);
        }
        if(s.support)printf("residual %d %d %.9g %.9g %.9g %d mask %d %d\n",m.f,ages[i],m.x,m.z,m.s,m.a,s.support,s.north);
    }
    for(auto &[key,r]:rows){
        auto [id,t,pos]=key;
        printf("family %d age%d %c",id,t,pos?'+':'-');for(int k:r)printf(" %d",k);puts("");
    }
}
void inverse14(){
    for(auto f:vector<Family>{{1601,1,4877,5782,-31500,-31400,{298,301}},
                              {1602,2,4455,6155,-31680,-31580,{314,317}},
                              {1606,2,4329,6077,-32424,-32324,{320,323}}}){
        inverse(f,3,6);inverse(f,10,5);
    }
}
const int faces[]={1548,1549,1550,1552,1553,1597,1599,1601,1602,1606,1612,1614,1615,1619};
struct Example14{M entry{},out{},rebound{};int dir=0; Box b{};};
struct Row{
    long tested=0,off=0,live=0,local=0,transfer=0,reb=0,turn=0,hit[2]{},in[2]{},pass[2]{},valid[2]{},straight=0;
    float best=-1e4,dist=1e6; Example14 close{};set<int> to[2]; Example14 e[2]{};
};
bool boxOK(M a,Box b){
    return a.y>=b.yl-.01f&&a.y<=b.yh+.01f&&a.x>=b.xl-.01f&&a.x<=b.xh+.01f&&a.z>=b.zl-.01f&&a.z<=b.zh+.01f;
}
bool possible(M a,Box b){
    int l=b.aligned?-23248:-23600,h=b.aligned?-23201:-23505;
    int turn=512*(b.n+1);
    return a.s>= (b.aligned?290.5f:288.390625f)-.16f*(b.n+1)
        && a.s<=(b.aligned?292.f:291.5f)+2.86f*(b.n+1)
        && (abs(int(s16(a.a-l)))<=turn+h-l);
}
void scan(int id,int density,Row &s){
    for(auto [x,z]:samples(ts[id],density)){
        Entry p{};if(!startPoint(id,x,z,p))continue;
        for(float v:{282.f,286.f,291.f,300.f,310.f,330.f,350.f,376.f})
        for(int a=-32768;a<32768;a+=512/density){
            p.input.a=a;p.input.s=v;
            auto m=slide303(p.input,0,1.f);
            ++s.tested;Exit e{};Contacts c{};
            if(m.s<281.3526f||!roll(p,m,c,e))continue;
            ++s.off;s.live+=live(e.end.f);s.best=max(s.best,e.end.y);
            bool local=descent(p.input);s.local+=local;
            bool checked=false;
            for(auto &b:windows[20][e.edge]){
                // The launch support is the last grounded point, NOT
                // the point above the drop in e.end.
                if(boxOK({e.preX,e.preY,e.preZ,0,0,e.edge},b)&&possible(e.end,b)){
                    if(!checked)++s.transfer; checked=true;if(canReach(e.end,0,b)){++s.straight;break;}
                }
            }
            for(int d:{-16384,-8192,0,8192,16384}){
                Air air{e.end};
                for(int i=1;i<=8;++i){
                    int u=air.test(d);
                    if(u==1)continue;
                    if(u==2){
                        ++s.reb;
                        if(air.m.f==1601){float score=hypotf(air.m.x-4877,air.m.z-5782)+.05f*abs(int(s16(air.m.a+31453)))+5*fabsf(air.m.s-299.622f);
                            if(score<s.dist){s.dist=score;s.close={p.input,e.end,air.m,d,{}};}}

                        bool ok[]={false,false},valid[]={false,false},passed[]={false,false},xy=false;
                        for(auto &b:windows[i][air.m.f]){
                            int k=b.aligned;
                            if(!boxOK(air.m,b))continue;
                            xy=true;if(!possible(air.m,b))continue;
                            if(!ok[k]){++s.hit[k];s.in[k]+=local;}
                            ok[k]=true;
                            s.to[k].insert(air.m.f);
                            if(!mustLand(air)){
                                if(!passed[k])++s.pass[k];passed[k]=true;
                                if(valid[k]||!canReach(air.m,air.vy,b))continue;
                                valid[k]=true;++s.valid[k];if(!s.e[k].entry.f||local)s.e[k]={p.input,e.end,air.m,d,b};
                            }
                        }
                        s.turn+=xy;
                    }
                    break;
                }
            }
        }
    }
}
int main(int argc,char**argv){
    if(argc==2){setup();allContacts(argv[1]);return 0;}
    assert(argc==4);int density=atoi(argv[3]);assert(density==1||density==2||density==4);
    setup();indexCeilings();regression();inverse14();load(argv[1],true);load(argv[2],false);
    Row r[14];
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(int i=0;i<14;i++)scan(faces[i],density,r[i]);
    puts("face tested off live descent maxY noBounce bounce matchBox transfer aligned localT localA openT openA suffixT suffixA suffixN");
    for(int i=0;i<14;i++){
        auto &s=r[i];
        printf("%d %ld %ld %ld %ld %.4f %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld\n",
           faces[i],s.tested,s.off,s.live,s.local,s.best,s.transfer,s.reb,s.turn,s.hit[0],s.hit[1],s.in[0],s.in[1],s.pass[0],s.pass[1],s.valid[0],s.valid[1],s.straight);
    }
    for(int i=0;i<14;i++)if(r[i].dist<1e6){auto &s=r[i];printf("1601 d %g",s.dist);s.close.entry.print();s.close.out.print();s.close.rebound.print();puts("");}
    for(int i=0;i<14;i++)for(int k=0;k<=1;k++)if(r[i].valid[k]){
        auto &e=r[i].e[k];
        printf("%d %s to",faces[i],k?"aligned":"transfer");
        for(int f:r[i].to[k])printf(" %d",f);
        printf(" example");e.entry.print();printf(" out");e.out.print();
        printf(" dir %d i%d n%d q%d at",e.dir,e.b.age,e.b.n,e.b.q);e.rebound.print();puts("");
    }
}
