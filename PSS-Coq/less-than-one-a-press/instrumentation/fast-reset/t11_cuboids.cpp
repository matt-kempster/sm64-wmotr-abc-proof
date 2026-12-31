// Linked T11 position/movement boxes. This static calculator checks the
// transition from every position in each box under specified stick angles.
// It does not calibrate camera motion or execute the later pickup.
// See docs/twin-cuboids.md. Use -ffp-contract=off and enabled assertions.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Need assertions and binary32 arithmetic"
#endif
#include <map>
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"
namespace twinbox {
int adj(int x){return x<=-8?x+6:x>=8?x-6:0;}
using Pad=std::pair<int,int>;
struct Control{int d;float m;};
Control stick(Pad raw,int cam,int a){
 float x=adj(raw.first),z=adj(raw.second),r=sqrtf(x*x+z*z);
 if(r>64){x*=64/r;z*=64/r;r=64;}
 return {s16(angle(-z,x)+cam-a),r/64*(r/64)};
}
const M land1={993.0001220703125f,-2369.000244140625f,-5614.00048828125f,307.6404724121094f,-14216,1510};
const M depart1={919.082275390625f,-2369.000244140625f,-5597.662109375f,306.1677551269531f,-14480,1653};
const M land2={691.2091064453125f,-2347.314453125f,-5777.87744140625f,301.09320068359375f,-13863,1033};
const M depart2={409.9150390625f,-2401.808349609375f,-5706.978515625f,302.0465393066406f,-13810,1653};

const M in0={1596.4561767578125f,-2270.000244140625f,-5740.78564453125f,310.340484619140625f,-14216,1508};
const M in1={1294.0675048828125f,-2318.000244140625f,-5677.25439453125f,308.990478515625f,-14216,1506};
const M flight={764.3099365234375f,-2369.000244140625f,-5795.8310546875f,303.531158447265625f,-14216,1504};

bool same(M a,M b){return a.x==b.x&&a.y==b.y&&a.z==b.z&&a.s==b.s&&a.a==b.a&&a.f==b.f;}
bool bodyFree(M m){
 float x=m.x,z=m.z,h;
 return !wall(x,m.y+60,z,50,0)&&!wall(x,m.y+30,z,24,0)
     &&floorAt(x,m.y,z,h)==m.f&&h==m.y&&m.y+160.f<ceiling(x,z,h);
}
bool slide(M m,int stored,Pad raw,int cam,M& out,bool first){
 if(!bodyFree(m))return false;
 auto c=stick(raw,cam,stored);
 auto v=slide303(m,c.d,c.m);
 Entry e{};e.x=m.x;e.z=m.z;e.input=m;
 Contacts t{};Exit r;
 if(!roll(e,v,t,r))return false;
 if(angle(v.vz,v.vx)!=v.yaw||r.end.f!=1653)return false;
 if(first){
    if(r.q!=1||t.size!=2||t.hits[0].id!=903||t.hits[1].id!=1034||!t.t11)return false;
 }else if(r.q!=4||t.size!=0)return false;
 out=r.end;return true;
}
bool firstLaunch(M in,M& out){return slide(in,-14216,{9,60},13234,out,true);}
bool second(M in,M& out){return slide(in,-14480,{-81,83},12994,out,false);}
bool neutral(M& m,float vy,int target){
 auto &[x,y,z,s,a,f]=m;
 float h;
 if(wall(x,y+60,z,50,0)||wall(x,y+30,z,24,0)||!floorAt(x,y,z,h))return false;
 s-=.35f;s-=1.f;
 for(int q=1;q<=4;q++){
    x+=.25f*(s*sn(a));z+=.25f*(s*cs(a));y+=.25f*vy;
    if(wall(x,y+150,z,50,q)||wall(x,y+30,z,50,q))return false;
    f=floorAt(x,y,z,h);if(!f||max(y,h)+160.f>=ceiling(x,z,h))return false;
    if(y<=h){y=h;return q==4&&target==1510&&f==1510&&h==land1.y;}
 }
 return f==1506&&target==1506;
}
struct Trace{
 M m[7];
 int reach(int from,M a){
    m[from]=a;
    switch(from){
       case 0:{
           m[1]=m[0];if(!neutral(m[1],-48,1506))return 0;
       } [[fallthrough]];
       case 1:{
           m[2]=m[1];if(!neutral(m[2],-52,1510))return 1;
       } [[fallthrough]];
       case 2:if(!firstLaunch(m[2],m[3]))return 2; [[fallthrough]];
       case 3:{
           Air air{m[3]};if(air.test(27136)!=1||air.m.f!=1504)return 3;
           m[4]=air.m;
       } [[fallthrough]];
       case 4:{
           Air air{m[4],-4};air.t=1;
           if(air.test(24848)!=-3||air.m.f!=1033||air.m.y!=land2.y)return 4;
           m[5]=air.m;
       } [[fallthrough]];
       case 5:if(!second(m[5],m[6]))return 5;
    }
    return 6+int(same(m[6],depart2));
 }
};
M const centersT11[]={in0,in1,land1,depart1,flight,land2,depart2};
float ulp(float v){return nextafterf(v,INFINITY)-v;}

struct Interval {
    float l,h;
    Interval(float low,float high):l(low),h(high){assert(low<=high);}
    Interval plus(Interval b)const{return {l+b.l,h+b.h};}
    Interval plus(float b)const{return {l+b,h+b};}
    Interval times(float b)const{return b>0?Interval(l*b,h*b):Interval(h*b,l*b);}
    Interval less(Interval b)const{return plus(b.times(-1));}
    Interval less(float b)const{return plus(-b);}
};
struct Prism{
   Interval x,y,z;
   bool walls(float offset,float radius)const{
       auto h=y.plus(offset);
       for(int i=cell(int(x.l));i<=cell(int(x.h));i++)
       for(int j=cell(int(z.l));j<=cell(int(z.h));j++)
       for(auto t:grid[i+dim*j].w){
           if(h.h<t->low||h.l>t->high)continue;
           Interval dist=x.times(t->x).plus(h.times(t->y)).plus(z.times(t->z)).plus(t->o);
           if(dist.l>radius||dist.h< -radius)continue;
           Interval p=t->proj?z.times(-1):x;
           bool miss=false;
           for(int k=0;k<3;k++){
               auto test=h.less(t->h[k]).times(-t->du[k]).less(p.less(t->u[k]).times(-t->dh[k]));
               if(t->pos?test.l>0:test.h<0)miss=true;
           }
           if(!miss){
               fprintf(stderr,"possible contact with %d at %.12g %.12g %.12g\n",t->id,x.l,y.l,z.l);
               return true;
           }
       }
       return false;
   }
   void floor(int f,bool landing)const{
      for(int x0=int(x.l);x0<=int(x.h);x0++)
      for(int z0=int(z.l);z0<=int(z.h);z0++)
      for(int y0=int(y.l);y0<=int(y.h);y0++){
          float h;
          assert(floorAt(x0,y0,z0,h)==f);
          assert(ceiling(x0,z0,h)>max(y.h,h)+160);
          if(landing)assert(h==land1.y&&y.h<=h);
          else assert(y.l>h);
      }
   }
};
void band(ostream& qtr){
   // Simultaneous intervals. Every X,Y,Z in the prism is checked.
   Prism p{{in0.x,in0.x+197*ulp(in0.x)},{-2274.525390625f,-2269.000244140625f},
           {in0.z-201*ulp(in0.z),in0.z}};
   int floor[]={1508,1506,1506,1506,1506,1509,1510,1510,1510};
   for(int i=0;i<9;i++){
     if(i)assert(!p.walls(150,50)&&!p.walls(30,50));
     p.floor(floor[i],i==8);
     qtr<<i<<','<<floor[i]<<','<<p.x.l<<','<<p.x.h<<','<<p.y.l<<','<<p.y.h<<','<<p.z.l<<','<<p.z.h<<'\n';
     if(i==8)break;
     if(i%4==0)assert(!p.walls(60,50)&&!p.walls(30,24));
     M m=i<4?in1:land1;
     float s=m.s,ds=ulp(s);
     Interval speeds{s-ds,s};
     p.x=p.x.plus(speeds.times(sn(m.a)).times(.25f));
     p.z=p.z.plus(speeds.times(cs(m.a)).times(.25f));
     p.y=p.y.plus(i<4?-12:-13);
   }
}

struct Offsets { int x0,x1,z0,z1; };
// Integer offsets in representable binary32 positions, without unit gaps.
constexpr Offsets extents[]={
    {0,197,-201,0}, {0,197,-201,0}, {0,394,-201,0}, {-1344,216,0,152},
    {-1040,676,-70,47}, {-1040,676,-70,47}, {-2080,1352,-70,47}
};
constexpr int timers[]={12,13,0,0,1,0,0};
constexpr int vertical[]={-48,-52,-56,0,-4,-8,0};
constexpr int camera[]={0,0,13234,13963,12927,12994,0};
constexpr Pad raw[]={{0,0},{0,0},{9,60},{-18,-101},{-27,-100},{-81,83},{0,0}};
constexpr const char* stages[]={"incoming","neutral","land1510","reset1","across","land1033","reset2"};
float adjust(float v,int i){return v+i*ulp(v);}
M here(int i,int dx,int dz,int speed){
    auto a=centersT11[i];a.x=adjust(a.x,dx);a.z=adjust(a.z,dz);
    a.s=adjust(a.s,speed);return a;
}
bool inNext(int i,const M& m){
    auto b=extents[i];
    auto l=here(i,b.x0,b.z0,i<3?-1:0);
    auto h=here(i,b.x1,b.z1,0);
    return m.f==l.f && m.a==l.a && m.y==l.y && m.x>=l.x && m.x<=h.x &&
        m.z>=l.z && m.z<=h.z && m.s>=l.s && m.s<=h.s;
}
bool sameMotion(Motion a,Motion b){
    return a.vx==b.vx&&a.vz==b.vz&&a.s==b.s&&a.yaw==b.yaw;
}
Motion fromGround(int i,int adjustSpeed){
    auto p=here(i,0,0,adjustSpeed);
    auto c=stick(raw[i],camera[i],i==2?-14216:-14480);
    return slide303(p,c.d,c.m);
}

// Reduce the 16 facings and two stored angles by equality of their
// lookup bins and of the complete uncapped first movement.
void inputs(){
    for(int st:{-14225,-14216})for(int a=-14224;a<=-14209;a++){
        assert(sn(a)==sn(-14216)&&cs(a)==cs(-14216));
        auto c=stick(raw[2],camera[2],st);
        for(int s:{-1,0}){
            M m=here(2,0,0,s);m.a=a;
            assert(sameMotion(slide303(m,c.d,c.m),fromGround(2,s)));
        }
    }
    for(int s:{-1,0}){
        auto v=fromGround(2,s);
        assert(v.yaw==depart1.a&&v.s==depart1.s);
    }
    auto f=fromGround(2,0),g=fromGround(5,0);
    assert(f.vx==-301.059112548828125f&&f.vz==55.696666717529297f);
    assert(g.vx==-292.88665771484375f&&g.vz==73.82088470458984375f);
    auto c=stick(raw[3],camera[3],depart1.a);
    assert(c.m==1.f&&(c.d&~15)==27136);
    // Resolve the missing camera poll from motion, without claiming
    // that every camera in this band can be generated by the controls.
    int matches=0;
    for(int d=0;d<65536;d+=16){
        Air a{flight,-4};a.t=1;
        if(a.test(d)==-3&&same(a.m,land2)){assert(d==24848);matches++;}
    }
    assert(matches==1);
    for(int yaw=-32768;yaw<=32767;yaw++){
        auto u=stick(raw[4],yaw,flight.a);
        assert(u.m==1.f&&(((u.d&~15)==24848)==(yaw>=12927&&yaw<=12942)));
    }
}

// Keep the paired coordinates across stages. Replacing their union by
// its rectangular hull would create many false exact joins.
using Point=pair<float,float>;
struct Link {
    M m;
    Point next[2];
    int count[2]={0,0};  // Incoming X/Z pairs at -3 that get here in each lane.
    int index;
};
map<Point,Link> graph[7];

void writeLinks(ostream& out){
    graph[6][{depart2.x,depart2.z}]={depart2,{}, {},1};
    out<<"stage,pair,x,y_min,y_max,z,next,lower_next_pair,reference_next_pair,lower_incoming_pairs,reference_incoming_pairs\n";
    for(int i=0;i<7;i++){
        int count[2]={};
        for(auto& [pos,l]:graph[i]){
            int dest[2]={};
            for(int lane=0;lane<2;lane++){
                if(i==0)l.count[lane]=1;
                count[lane]+=l.count[lane];
                if(i<6){
                    auto &n=graph[i+1].at(l.next[lane]);
                    dest[lane]=n.index;
                    n.count[lane]+=l.count[lane];
                }
            }
            out<<stages[i]<<','<<l.index<<','<<pos.first<<','
               <<(i<2?-2274.525390625f-48*i:l.m.y)<<','
               <<(i<2?-2269.000244140625f-48*i:l.m.y)<<','<<pos.second<<',';
            if(i<6)out<<stages[i+1]<<','<<dest[0]<<','<<dest[1];
            else out<<",,";
            out<<','<<l.count[0]<<','<<l.count[1]<<'\n';
        }
        for(int n:count)assert(n==50);
    }
}

struct Stats {int points=0,closed=0;};
Stats check(int i,ostream& joins){
    Stats result;
    auto box=extents[i];
    for(int dx=box.x0;dx<=box.x1;dx++)for(int dz=box.z0;dz<=box.z1;dz++){
        M p=here(i,dx,dz,0);
        bool matched=false;
        Link join{p,{}, {},0};
        for(int ds=0;ds>=(i<3?-1:0);ds--){
            Trace t;
            int end=t.reach(i,here(i,dx,dz,ds));
            assert(end>=6);
            assert(inNext(i+1,t.m[i+1]));
            // The narrower set is a match one movement AFTER the first
            // departure. Require the 1033 landing and later output too.
            bool hit=end==7;
            if(hit&&i<=4)assert(same(t.m[4],flight));
            if(hit&&i<=5)assert(same(t.m[5],land2));
            if(hit){
                auto& n=t.m[i+1];
                join.next[ds+1]={n.x,n.z};
                if(i>=3)join.next[0]=join.next[1];
            }
            if(ds==0)matched=hit;else assert(matched==hit);
        }
        result.points++;
        if(matched){
            join.index=++result.closed;
            assert(graph[i].emplace(make_pair(p.x,p.z),join).second);
            if(i==0)joins<<result.closed<<','<<dx<<','<<dz<<','<<p.x<<','<<p.z
                       <<",-2274.525390625,-2269.000244140625\n";
        }
    }
    return result;
}
void emit(ostream& csv,int i,int ds,Stats stats){
    auto b=extents[i];
    // At reset 1 the two input lanes can still differ in VX and
    // capped slide VX. Their rounded forward speeds already coincide.
    auto l=here(i,b.x0,b.z0,i<3?ds:0),h=here(i,b.x1,b.z1,i<3?ds:0);
    auto y0=i<2?-2274.525390625f-48*i:l.y;
    auto y1=i<2?-2269.000244140625f-48*i:h.y;
    auto stored=i<3?"-14225|-14216":(i==6?"-13810":"-14480");
    float vx=l.s*sn(l.a),vz=l.s*cs(l.a),sx=vx,sz=vz;
    if(i==3||i==6){
        auto m=fromGround(i-1,ds);
        assert(l.s==m.s);
        vx=m.vx;vz=m.vz;sx=vx*100/m.s;sz=vz*100/m.s;
    }
    csv<<stages[i]<<','<<(i>=4?"both":ds<0?"lower":"reference")<<','<<i-3<<','<<((i==2||i==5)?"grounded":"airborne")
       <<','<<l.f<<','<<timers[i]<<",0,"<<l.x<<','<<h.x<<','<<y0<<','<<y1
       <<','<<l.z<<','<<h.z<<','<<l.s<<','<<(i<3?-14224:l.a)<<','<<(i<3?-14209:l.a)
       <<','<<stored<<','<<vertical[i]<<','<<vx<<','<<vz<<','<<sx<<','<<sz;
    if(i<6){
        csv<<','<<raw[i].first<<','<<raw[i].second<<',';
        if(camera[i])csv<<camera[i];
        csv<<',';
        if(camera[i])csv<<(i==4?12942:camera[i]);
        csv<<','<<stats.points<<','<<stats.closed<<','<<stages[i+1];
    }else csv<<",,,,,,,";
    csv<<'\n';
}

void checkInputs(){
    // Both touchdowns select a slide even with the first bounce unused.
    assert(ts[1510].y<.9848077f&&ts[1033].y<.9848077f);
    Trace ref;
    assert(ref.reach(0,in0)==7);
    for(int j=0;j<7;j++)assert(same(ref.m[j],centersT11[j]));
    // Negative controls. Same X/Z, speed, facing and inputs, but one
    // float height lower lands early and one higher misses that poll.
    for(auto y:{nextafterf(-2274.525390625f,-INFINITY),nextafterf(-2269.000244140625f,INFINITY)}){
        auto a=in0;a.y=y;
        assert(ref.reach(0,a)==1);
    }
    auto wrong=here(0,1,0,0);
    assert(ref.reach(0,wrong)==6);
    assert(ref.reach(0,here(0,2,0,0))==7);
    auto miss=here(0,198,0,0);
    assert(ref.reach(0,miss)<6);
}

// The one archive visit inside the land1510 position box. This is
// an existing slide. Use the stored vector, not facing times speed.
void pillar(){
    const M state={993.0001220703125f,-2369.000244140625f,-5614.00146484375f,
                   65.945709228515625f,-26552,1510};
    assert(bodyFree(state));
    const float sx=-64.53907012939453f,sz=13.547867774963379f;
    assert(angle(sz,sx)==-14225&&sqrtf(sx*sx+sz*sz)==state.s);
    int count=0,takeoffs=0,pairs=0,first903=0;
    float best=0,low=1e6,lowX=1e6;
    Pad bestPad;
    for(int i=-128;i<128;++i)for(int j=-128;j<128;++j){
        auto c=stick({i,j},8991,-14225);
        auto u=slideVector303(state,sx,sz,c.d,c.m);
        if(best<u.s){best=u.s;bestPad={i,j};}
        low=min(low,u.s);
        lowX=min(lowX,state.x+ts[1510].y*(u.vx*.25f));
        float x=state.x,y=state.y,z=state.z,h;
        int f=1510; Contacts hits{};
        for(int q=1;q<=4;q++){
            x+=ts[f].y*(u.vx*.25f);z+=ts[f].y*(u.vz*.25f);
            wall(x,y+30,z,24,q,hits);
            wall(x,y+60,z,50,q,hits);
            if(q==1&&hits.size&&hits.hits[0].id==903)first903++;
            f=floorAt(x,y,z,h);
            assert(f&&ceiling(x,z,h)>max(h,y)+160);
            if(y>h+100.f){++takeoffs;break;}
            y=h;
        }
        ++count;pairs+=hits.t11;
        if(i==9&&j==60){
            assert(x==984.2100830078125f&&y==-2381.440673828125f&&z==-5675.76611328125f);
            assert(f==1511&&u.s==66.15399932861328f&&u.yaw==-26040);
            assert(u.vx==-65.3644027709961f&&u.vz==10.1905059814453125f);
        }
    }
    printf("pillar: %d stick pairs, speeds %.9f .. %.9f, best (%d,%d), min intended q1 X %.9f, first 903 %d, T11 pairs %d, takeoffs %d\n",
        count,low,best,bestPad.first,bestPad.second,lowX,first903,pairs,takeoffs);
    assert(count==65536&&takeoffs==0&&pairs==0&&first903==0);
}

void generate(const string& dir){
    ostringstream csv,joins,quarters,links;
    csv<<setprecision(17)<<"stage,lane,update,butt_slide,floor,timer,action_state,x_min,x_max,y_min,y_max,z_min,z_max,"
        "speed,facing_min,facing_max,stored_yaw_options,vy,vx,vz,slide_vx,slide_vz,next_stick_x,next_stick_y,"
        "camera_min,camera_max,xz_pairs,xz_rejoin,next\n";
    joins<<setprecision(17)<<"column,x_steps,z_steps,x,z,y_min,y_max\n";
    quarters<<setprecision(17)<<"quarter,floor,x_min,x_max,y_min_raw,y_max_raw,z_min,z_max\n";
    inputs();
    band(quarters);
    checkInputs();
    pillar();
    for(int i=0;i<=6;i++){
        Stats s;
        if(i<6){
            s=check(i,joins);
            printf("%s %d pairs, %d exact continuations\n",stages[i],s.points,s.closed);
            if(i==0)assert(s.points==39996&&s.closed==50);
        }
        // After launch the previous speed may change the movement
        // vector that was just used. The first air turn rebuilds it.
        if(i<3||(i==3&&!sameMotion(fromGround(2,-1),fromGround(2,0))))emit(csv,i,-1,s);
        emit(csv,i,0,s);
    }
    links<<setprecision(17);
    writeLinks(links);
    for(auto p:{make_pair("t11-links.csv",links.str()),make_pair("t11-cuboids.csv",csv.str()),make_pair("t11-columns.csv",joins.str()),
                make_pair("t11-quarters.csv",quarters.str())}){
        ofstream file(dir+"/"+p.first);
        assert(file);file<<p.second;file.close();assert(file);
    }
}
}
#ifndef T11_CUBOIDS_LIBRARY
int main(int argc,char **argv){
    if(argc!=2){cerr<<"usage: t11_cuboids OUTPUT_DIRECTORY\n";return 2;}
    init();indexCeilings();twinbox::generate(argv[1]);
}
#endif
