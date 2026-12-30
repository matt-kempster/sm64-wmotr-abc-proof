// Cover the 449 rebound cells by forward intervals up to the first bend.
// Input positions include every fraction in each row, with all headings
// and speeds in the union's outer ranges. Independent X/Z velocities may
// change even between successive quarters of the same air update. Keep
// uncertainty about wall pushes, including overlapping triangles.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Need assertions and normal binary32 rounding
#endif
#define PSS_BEND_LIBRARY
#include "leadbendsample.cpp"
namespace bend {
int relax=2;
struct Span{
    float l,h;
    Span():l(1e6),h(-1e6){}
    Span(float x):l(x),h(x){}
    Span(float l,float h):l(l),h(h){}
    float width()const{return h-l;}
    float mid()const{return (l+h)*.5f;}
    void add(Span b){l=min(l,b.l);h=max(h,b.h);}
    Span operator+(Span b)const{return {l+b.l,h+b.h};}
    Span operator-(Span b)const{return {l-b.h,h-b.l};}
    Span operator*(float c)const{return c>=0?Span(l*c,h*c):Span(h*c,l*c);}
    Span clip(float x,float y)const{return {max(x,l),min(y,h)};}
};
struct Region{
    Span x,z;
    bool empty()const{return x.l>x.h||z.l>z.h;}
    void add(Region b){x.add(b.x);z.add(b.z);}
    void show()const{printf(" x[%.3f,%.3f] z[%.3f,%.3f]",x.l,x.h,z.l,z.h);}
};
constexpr int tile=8,nrow=8192/tile;
struct Mesh{
    vector<int> list;
    vector<Region> grid;
    Mesh():grid(nrow*nrow){}
    void clear(){for(int i:list)grid[i]=Region{};list.clear();}
    void add(Region p){
        if(p.empty())return;
        assert(p.x.l>0&&p.z.l>0&&p.x.h<8192&&p.z.h<8192);
        for(int i=int(p.x.l)/tile;i<=int(p.x.h)/tile;i++)
        for(int j=int(p.z.l)/tile;j<=int(p.z.h)/tile;j++){
            int k=i*nrow+j;
            if(grid[k].empty())list.push_back(k);
            grid[k].add({p.x.clip(i*tile,i*tile+tile),p.z.clip(j*tile,j*tile+tile)});
        }
    }
    Region bounds(){
        Region u;for(int i:list)u.add(grid[i]);return u;
    }
};
struct Image {
    Region rect;
    bool upper;
};
// If the first covering face is eligible at the lowest Y and even
// the highest Y cannot clear it, this flight would land here.
Region freeAir(Region p,Span y){
    Region out;
    for(int u=int(p.x.l);u<=int(p.x.h);u++)
    for(int v=int(p.z.l);v<=int(p.z.h);v++){
        float h;
        bool must=false;
        for(auto t:grid[box(u,v)].f)if(t->contains(u,v)){
            h=t->floor(u,v);
            must=int(y.l)>=h-78&&y.h<=h;
            break;
        }
        if(!must)out.add({p.x.clip(u,u+1),p.z.clip(v,v+1)});
    }
    return out;
}
using Set=vector<Image>;
// Classify the triangle's plane and projected side tests.
int classification(const Tri&t,Span x,Span y,Span z,float r,Span &d){
    if(y.l>t.high||y.h<t.low)return 0;
    d=x*t.x+y*t.y+z*t.z+t.o;
    if(d.l>r||d.h< -r)return 0;
    bool sure=y.l>=t.low&&y.h<=t.high&&d.l>=-r&&d.h<=r;
    Span p=t.proj?z*(-1):x;
    for(int j=0;j<3;j++){
        auto side=(Span(t.h[j])-y)*t.du[j]-(Span(t.u[j])-p)*t.dh[j];
        if(!t.pos)side=side*(-1);
        if(side.l>0)return 0;
        if(side.h>0)sure=false;
    }
    return sure?2:1;
}
struct Hit{Tri* t;Span offset;};
struct Scan{
    int lo,hi;
    bool bonk(int angle)const{
        int m=angle-s16(lo);
        m=s16(m);
        if(m<0)m+=65536;
        return m-(hi-lo)>24576&&m<65536-24576;
    }
    void images(Region p,Span y,float r,int mode,bool upper,const vector<Tri*>& walls,Set&out){
        if(p.empty())return;
        // In particular split at the seam of 1347 and 1348. Keep the
        // exact binary32 endpoint, where both can hit in the same poll.
        for(float seam:{3820.f,4525.f,5215.f,3315.f})if(p.z.l<=seam&&p.z.h>=seam&&p.z.l<p.z.h){
            Span z=p.z;
            if(z.l<seam)images({p.x,{z.l,nextafterf(seam,-INFINITY)}},y,r,mode,upper,walls,out);
            images({p.x,seam},y,r,mode,upper,walls,out);
            if(z.h>seam)images({p.x,{nextafterf(seam,INFINITY),z.h}},y,r,mode,upper,walls,out);
            return;
        }
        Hit hits[12];int n=0;
        unsigned forced=0;
        for(auto t:walls){
            Span d;
            int k=classification(*t,p.x,y,p.z,r,d);
            if(!k)continue;
            assert(n<12);
            if(k==2)forced|=1u<<n;
            hits[n++]={t,Span(r)-d.clip(-r,r)};
        }
        float w=max(p.x.width(),p.z.width());
        if(n&&w>1.25f){
            Region a=p,b=p;
            if(p.x.width()>=p.z.width())a.x.h=b.x.l=p.x.mid();
            else a.z.h=b.z.l=p.z.mid();
            images(a,y,r,mode,upper,walls,out);
            images(b,y,r,mode,upper,walls,out);
            return;
        }
        // Every subset containing all mandatory contacts. As in the
        // game's wall query, the first four hits determine the selected
        // entry and every offset uses the original queried position.
        for(unsigned k=forced;k<(1u<<n);k=(k+1)|forced){
            Region q=p;
            int count=0,angle=0,id=0;
            for(int j=0;j<n;j++)if(k&(1u<<j)){
                auto [t,offset]=hits[j];
                q.x=q.x+offset*t->x;
                q.z=q.z+offset*t->z;
                if(++count<=4){angle=t->ang;id=t->id;}
            }
            if(mode&&!upper&&count&&bonk(angle)&&(!relax||id==1348||id==1349))continue;
            out.push_back({q,upper||(mode==1&&count)});
        }
    }
    void poll(Region p,Span y,float r,int mode,bool upper,Set&out){
        assert(0<p.x.l&&0<p.z.l&&p.x.h<8192&&p.z.h<8192);
        for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
        for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
            float u=(i<<bits)-8192,v=(j<<bits)-8192;
            images({p.x.clip(u,u+(1<<bits)),p.z.clip(v,v+(1<<bits))},y,r,mode,upper,grid[i+dim*j].w,out);
        }
    }
    void step(Mesh &src,Mesh&dst,Span y,bool isAir,Region v){
        dst.clear();
        Set a,b;
        for(int i:src.list){
            Region p=src.grid[i];p.x=p.x+v.x;p.z=p.z+v.z;
            a.clear();b.clear();
            poll(p,y+(isAir?150.f:60.f),50,isAir?1:0,false,a);
            for(auto &u:a)poll(u.rect,y+30,isAir?50:24,isAir?2:0,u.upper,b);
            for(auto &u:b)dst.add(isAir&&y.h>=-301?freeAir(u.rect,y):u.rect);
        }
        swap(src,dst);
    }
};
int run(int alow,int ahigh,float vlow,float vhigh,bool verbose){
    static Mesh m,n;
    m.clear();n.clear();
    Span y;
    for(auto &c:cells)if(c.a<=ahigh&&c.b>=alow&&c.l<=vhigh&&c.u>=vlow){
        m.add({{float(c.x),float(c.x+1)},{float(c.z),float(c.z+1)}});
        y.add(c.h);
    }
    for(int i=1;i<=8;i++){
        int lo=alow-513*i,hi=ahigh+513*i;
        if(relax<3){
            lo=max(lo,-23728-513*(32-i));
            hi=min(hi,-23721+513*(32-i));
        }
        Scan scan{lo,hi};
        Region v;
        for(int t=lo&~15;t<=hi;t+=16){
            auto [a,b]=costs.speed(t,t+15,32-i);
            Span s(vlow-2.86f*i,vhigh+.16f*i);
            if(relax<2)s=s.clip(a,b);
            if(s.l>s.h)continue;
            v.x.add(s*sn(t)*.25f);
            v.z.add(s*cs(t)*.25f);
        }
        if(v.empty())return 0;
        scan.step(m,n,y,false,{0,0});
        for(int q=1;q<=4;q++){
            y=y+((2.f-4*(i-1))*.25f);
            scan.step(m,n,y,true,v);
            if(verbose){
                printf("%d.%d %zu",i,q,m.list.size());
                if(!m.list.empty())m.bounds().show();
                printf(" vel");v.show();puts("");fflush(stdout);
            }
            if(!m.list.size())return (i-1)*4+q;
        }
    }
    return 99;
}
}
int main(int argc,char**argv){
    using namespace bend;
    assert(argc>=2);start(argv[1]);
    assert(ts[1348].ang==-9410&&ts[1349].ang==-9410);
    for(const auto &c:cells){
        assert(c.a>=-39312&&c.b<=-38369&&c.l>=313&&c.u<=358);
    }
    int size=argc>2?atoi(argv[2]):1024,ds=argc>3?atoi(argv[3]):64;
    // Default: mode 2, one large interval over the whole input range.
    // Mode 1 adds the joint turn-speed bound. Mode 0 also refuses other
    // guaranteed knockbacks. Mode 3 removes the eventual facing test.
    if(argc>=5)relax=atoi(argv[4]);
    assert(size>0&&ds>0&&relax>=0&&relax<=3);
    int cnt=0,open=0,hist[100]{};
    for(int a=-39312;a<=-38369;a+=size)
    for(int s=313;s<=357;s+=ds){
        int k=run(a,min(a+size-1,-38369),s,min(s+ds,358),argc==2||argc>5);
        ++hist[k];cnt++;
        if(k==99&&open++<20)printf("open %d %d\n",a,s);
    }
    printf("regions %d survivors %d\n",cnt,open);
    for(int i=0;i<=99;i++)if(hist[i])printf("q %d count %d\n",i,hist[i]);
    if(argc==2)assert(cnt==1&&hist[27]==1);
}
