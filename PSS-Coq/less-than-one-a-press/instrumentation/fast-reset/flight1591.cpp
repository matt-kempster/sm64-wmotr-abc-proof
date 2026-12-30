// Bidirectional interval screen from the specified 1591 bounce.
// Compile with -ffp-contract=off. All headings here are unwrapped.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
namespace flight1591 {
constexpr int initial=29869, finish=41936, last=42031;
constexpr int join=26, slew=513; // RorySteering.costs, including yaw rounding
constexpr float vmax=291.5f,vmin=288.390625f;
constexpr double weight=.625;
double value(float x,float z){return weight*x+z;}
struct Cell {
    double top=-1e9;
    Step p{{1e6,-1e6},0,{1e6,-1e6}};
    bool valid()const{return p.x.l<=p.x.h&&p.z.l<=p.z.h;}
    void add(Step a,double bound=1e9){
        top=max(top,min(bound,value(a.x.h,a.z.h)));
        p.x=hull(p.x,a.x);p.z=hull(p.z,a.z);p.y=a.y;
    }
};
bool intersect(Step &p,Step b) {
    p.x={max(p.x.l,b.x.l),min(p.x.h,b.x.h)};
    p.z={max(p.z.l,b.z.l),min(p.z.h,b.z.h)};
    return p.x.l<=p.x.h && p.z.l<=p.z.h;
}
I drift(int a,int b,I v,I side,bool x) {
    auto trig=x?sn:cs;
    I out(1e6,-1e6);
    for(int h=a&~15;h<=b;h+=16)
        out=hull(out,v*trig(h)+side*trig(h+16384));
    return out*.25f;
}
float y[135];
void initY(){
    y[0]=ts[1591].floor(5231,5069);
    assert(y[0]==-222.570633f);
    for(int i=0;i<134;i++)y[i+1]=y[i]+max(-75,2-4*(i/4))*.25f;
}
// In addition to retaining all predecessors in pre(), check if a
// last wall correction can intersect the target at all. A possible
// match is inconclusive. A miss across all cells rules out that push.
int possibleHits=0;
bool touched(Step a,float r,const vector<Tri*>& list,Step want,int depth=0){
    if(!image(a,r,list,want))return false;
    if(depth>=16)return true;
    Step b=a;
    if(a.x.w()>a.z.w())a.x.h=b.x.l=(a.x.l+a.x.h)*.5f;
    else a.z.h=b.z.l=(a.z.l+a.z.h)*.5f;
    return touched(a,r,list,want,depth+1)||touched(b,r,list,want,depth+1);
}
void rewindWall(Step &p,float up,float r){
    for(auto &b:blocks){
        float margin=1+101*b.walls->size();
        if(p.x.l>b.x.h+margin||p.x.h<b.x.l-margin||
           p.z.l>b.z.h+margin||p.z.h<b.z.l-margin)continue;
        if(touched({b.x,p.y+up,b.z},r,*b.walls,p)){possibleHits++;break;}
    }
    pre(p,up,r);
}
// Reverse only the freefall suffix, incl. body polls before movement.
bool tail(int cut,Step &p,bool verbose){
    p={{1489,1512},y[134],{-2788,-2765}};
    for(int k=34;k>cut;k--){
        int rem=34-k;
        I v(vmin-.16f*rem,vmax+2.86f*rem),side=rem?I(-10,10):I(9.5f,10);
        I dx=drift(finish,last,v,side,true),dz=drift(finish,last,v,side,false);
        for(int q=rem?4:2;q>0;q--){
            rewindWall(p,30,50);rewindWall(p,150,50);
            p.x=p.x-dx+I(-.002f,.002f);p.z=p.z-dz+I(-.002f,.002f);
            p.y=y[4*(k-1)+q-1];
        }
        if(verbose){printf("before %d",k);p.show();puts("");}
        if(k==cut+1&&!refine(p,switchHere))return false;
        rewindWall(p,30,24);rewindWall(p,60,50);
    }
    return true;
}
// For a compulsory hit, test every wall that might be returned,
// including simultaneous contacts. A steep impact with the upper
// query takes precedence. The two body queries never cause knockback.
float eps=.5f;
struct Hit {
    Step p;
    int n=0,wall=0;
};
template<typename F> void query(Step p,float up,float radius,F consume) {
    I y0=p.y+up;
    auto crop=[](I v,int i){
        float x=(i<<bits)-8192;
        return I(max(v.l,x-1),min(v.h,x+(1<<bits)));
    };
    assert(inrange(p.x.l,p.z.l)&&inrange(p.x.h,p.z.h));
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
        I x=crop(p.x,i),z=crop(p.z,j);
        vector<Hit> out{{{x,p.y,z}}};
        for(auto t:grid[i+dim*j].w){
            if(y0.l>t->high||y0.h<t->low)continue;
            I d=x*t->x+y0*t->y+z*t->z+t->o;
            if(d.l>radius||d.h< -radius)continue;
            bool all=d.l>=-radius&&d.h<=radius;
            I u=t->proj?z*(-1):x;
            bool skip=false;
            for(int k=0;k<3;k++){
                I side=(t->h[k]-y0)*t->du[k]-(t->u[k]-u)*t->dh[k];
                if(!t->pos)side=side*(-1);
                if(side.l>0)skip=true;
                if(side.h>0)all=false;
            }
            if(skip)continue;
            I push(radius-min(d.h,radius),radius-max(d.l,-radius));
            int n=out.size();
            for(int k=0;k<n;k++) {
                if(!all)out.push_back(out[k]);
                Hit &q=out[k];
                if(++q.n<=4)q.wall=t->id;
                q.p.x=q.p.x+push*t->x;q.p.z=q.p.z+push*t->z;
            }
        }
        for(auto q:out)consume(q);
    }
}
// Keep early states near different sections of the rail separate.
using Tiles=unordered_map<int,Cell>;
constexpr float sizeOfTile=4;
void tile(Tiles& out,Step p) {
    float d=sizeOfTile;
    assert(p.x.l>0 && p.z.l>0);
    for(int i=int(p.x.l/d);i<=int(p.x.h/d);i++)
    for(int j=int(p.z.l/d);j<=int(p.z.h/d);j++){
        Step s=p;
        if(intersect(s,{{i*d,(i+1)*d},p.y,{j*d,(j+1)*d}}))out[16384*i+j].add(s);
    }
}
void pairPass(Step p,int a,int b,Tiles &all,bool body){
    if(max(p.x.w(),p.z.w())>eps){
        bool wide=p.x.w()>p.z.w();
        I i=wide?p.x:p.z;
        float mid=(i.l+i.h)*.5f;
        for(I range:{I(i.l,mid),I(mid,i.h)})
            pairPass({wide?range:p.x,p.y,wide?p.z:range},a,b,all,body);
        return;
    }
    query(p,body?60:150,50,[&](Hit u){
        query(u.p,30,body?24:50,[&](Hit l){
            int w=u.wall?u.wall:l.wall;
            if(!body&&w&&abs(int(s16(ts[w].ang-a)))>24576+(b-a))return;
            if(body||refine(l.p,air))tile(all,l.p);
        });
    });
}
// After the rail, keep an upper bound on Z + 5X/8 in addition to the
// X and Z intervals. Split near walls only. Each possible hit can
// increase the bound up to the score of its entire output rectangle.
void project1591(Step p,double bound,float up,float radius,Cell& dest) {
    if(value(p.x.l,p.z.l)>bound)return;
    bool split=false;
    query(p,up,radius,[&](Hit h){
        if(!h.n){dest.add(h.p,bound);return;}
        if(max(p.x.w(),p.z.w())>6){split=true;return;}
        dest.add(h.p);
    });
    if(!split)return;
    bool wide=p.x.w()>p.z.w();
    I i=wide?p.x:p.z;
    float mid=(i.l+i.h)*.5f;
    for(I range:{I(i.l,mid),I(mid,i.h)})
        project1591({wide?range:p.x,p.y,wide?p.z:range},bound,up,radius,dest);
}
bool pass(Cell &src,float up,float r){
    Cell dest;
    project1591(src.p,src.top,up,r,dest);
    src=dest;
    return dest.valid();
}
bool forward(int cut,int width,bool verbose,bool wide) {
    Step goal{0,0,0};
    if(!tail(cut,goal,verbose)){printf("cut%d no gap\n",cut);return false;}
    printf("cut%d goal",cut);goal.show();puts("");
    // Undo the last turns, even allowing incompatible X and Z extrema.
    Step back=goal;
    for(int k=cut;k>join;k--){
        int turns=slew*(cut-k);
        I v(vmin-.16f*(34-k),vmax+2.86f*(34-k));
        I dx=drift(finish-turns,last+turns,v,0,true),dz=drift(finish-turns,last+turns,v,0,false);
        for(int j=4;j>0;j--){
            rewindWall(back,30,50);rewindWall(back,150,50);
            back.x=back.x-dx+I(-.002f,.002f);back.z=back.z-dz+I(-.002f,.002f);
            back.y=y[4*(k-1)+j-1];
        }
        rewindWall(back,30,24);rewindWall(back,60,50);
        if(verbose){printf("gate k%d",k-1);back.show();printf(" minimum %.4f\n",value(back.x.l,back.z.l));}
    }
    printf("Possible wall polls after k26: %d\n",possibleHits);
    int n=65536/width;
    vector<Cell> prev(n);
    vector<Tiles> old(n);
    // The larger box uses a common floor query (5231,5069).
    int lo=wide?29853:initial,hi=wide?29885:initial;
    I speed=wide?I(308,308.5f):I(308.23938f);
    Step start=wide?Step{{5231,5232},y[0],{5069,5070}}:Step{5231.28564f,y[0],5069.52881f};
    for(int i=lo/width;i<=hi/width;i++)tile(old[i],start);
    for(int k=1;k<=join;k++){
        vector<Tiles> layer(n);
        vector<Cell> next(n);
        Cell all;
        int bins=0;
        for(int i=0;i<n;i++){
            int a=max({i*width,lo-slew*k,finish-slew*(cut-k)});
            int b=min({i*width+width-1,hi+slew*k,last+slew*(cut-k)});
            if(a>b)continue;
            // Intersect velocity bounds from both endpoints. The suffix
            // grants the full acceleration allowance during freefall.
            int turn1=max({0,a-hi,lo-b}),turn2=max({0,finish-b,a-last});
            double l=available(k,turn1),r=available(cut-k,turn2);
            I v(max(speed.l-1.35*k-l,vmin-.16*(34-cut)+1.35*(cut-k)-r)-.001,
                min(speed.h-1.35*k+l,vmax+2.86*(34-cut)+1.35*(cut-k)+r)+.001);
            if(v.l>v.h)continue;
            if(k<=9) {
                Tiles from;
                for(int j=(a-slew)/width;j<=(b+slew)/width;j++)
                    for(auto &[m,c]:old[j])from[m].add(c.p);
                I dx=drift(a,b,v,0,true),dz=drift(a,b,v,0,false);
                for(int q=0;q<=4;q++){
                    Tiles to;
                    for(auto &[m,c]:from){
                        Step p=c.p;
                        if(q){p.x=p.x+dx;p.z=p.z+dz;p.y=y[4*(k-1)+q];}
                        pairPass(p,a,b,to,!q);
                    }
                    from.swap(to);
                }
                if(from.empty())continue;
                for(auto &[m,c]:from){next[i].add(c.p);all.add(c.p);}
                layer[i].swap(from);
                bins++;
                continue;
            }
            Cell src;
            for(int j=(a-slew)/width;j<=(b+slew)/width;j++)
                if(prev[j].valid())src.add(prev[j].p,prev[j].top);
            if(!src.valid())continue;
            if(!pass(src,60,50)||!pass(src,30,24))continue;

            I dx=drift(a,b,v,0,true),dz=drift(a,b,v,0,false);
            double advance=-1e9;
            for(int h=a&~15;h<=b;h+=16){
                I x=v*sn(h)*.25f,z=v*cs(h)*.25f;
                advance=max(advance,value(x.h,z.h)+.002);
            }
            bool live=true;
            for(int q=1;q<=4;q++){
                src.p.x=src.p.x+dx;src.p.z=src.p.z+dz;src.p.y=y[4*(k-1)+q];
                src.top+=advance;
                if(!pass(src,150,50)||!pass(src,30,50)){live=false;break;}
            }
            if(!live)continue;
            next[i]=src;all.add(src.p,src.top);bins++;
        }
        if(!bins){printf("empty k%d\n",k);return false;}
        if(verbose||k==join){
            printf("k%d bins%d",k,bins);all.p.show();
            printf(" bound %.4f needed %.4f\n",all.top,value(back.x.l,back.z.l));
        }
        old.swap(layer);
        prev.swap(next);
        if(k==join)return intersect(all.p,back)&&all.top>=value(back.x.l,back.z.l);
    }
    abort();
}
}
#ifndef PSS_FLIGHT1591_LIBRARY
int main(int argc,char**argv){
    using namespace flight1591;
    setup();initY();
    bool wide=argc>=2&&string(argv[1])=="wide";
    int width=argc>2?atoi(argv[2]):32;
    assert(width==16||width==32);
    assert(argc<2||wide||string(argv[1])=="exact");
    printf("1591 %s heading width %d\n",wide?"wide":"exact",width);
    printf("q1 %.8f q2 %.8f\n",y[133],y[134]);
    // Timer starts at one. Transfer before movement k requires 1+k>30.
    for(int cut=33;cut>=29;cut--){
        possibleHits=0;
        bool open=forward(cut,width,true,wide);
        printf("cut %d %s\n",cut,open?"open":"excluded");
    }
}
#endif
