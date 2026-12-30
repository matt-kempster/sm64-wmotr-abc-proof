// Check n ordinary post-rebound movements, retaining both eastward and
// westward oblique displacement bounds. No predecessor is inferred from
// a surviving bin. The original airleadcone bins are input constraints.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main airleadcone_main
#include "airleadcone.cpp"
#undef main
#pragma GCC diagnostic pop

namespace projection {
using namespace cone;
constexpr double weights[]={-2.,-.5,-.25,.375,1.};
constexpr int N=size(weights);
constexpr float pad=.005f;
struct Box2 {
    I x,z;
    array<double,N> high;
    Box2(I x,I z):x(x),z(z){
        for(int i=0;i<N;i++)high[i]=maximum(i,x,z);
    }
    static double maximum(int i,I u,I v){
        double w=weights[i];
        return w*(w>0?u.h:u.l)-v.l;
    }
    bool trim(I& u,I& v)const{
        for(int i=0;i<N;i++){
            double w=weights[i];
            v.l=max(v.l,float(w*(w>0?u.l:u.h)-high[i]-pad));
            if(w>0)u.h=min(u.h,float((high[i]+v.h)/w+pad));
            else u.l=max(u.l,float((high[i]+v.h)/w-pad));
        }
        return u.l<=u.h&&v.l<=v.h;
    }
    bool intersect(Step out){
        x={max(x.l,out.x.l),min(x.h,out.x.h)};
        z={max(z.l,out.z.l),min(z.h,out.z.h)};
        if(!trim(x,z))return false;
        for(int i=0;i<N;i++)high[i]=min(high[i],maximum(i,x,z));
        return true;
    }
    bool poll(I y,float r,Step out){
        I X=x,Z=z;
        auto H=high;
        auto tile=[&](auto &&self,const Block &b,I u,I v)->void{
            if(!trim(u,v))return;
            I a=u,c=v;
            array<double,N> gain{};
            bool changed=false;
            for(auto t:*b.walls){
                if(y.l>t->high||y.h<t->low)continue;
                I d=u*t->x+y*t->y+v*t->z+t->o;
                if(d.l>r||d.h< -r)continue;
                I coord=t->proj?v*(-1):u;
                bool ok=true;
                for(int k=0;k<3;k++){
                    I side=(I(t->h[k])-y)*t->du[k]-(I(t->u[k])-coord)*t->dh[k];
                    if((t->pos?side:side*(-1)).l>0)ok=false;
                }
                if(!ok)continue;
                I push(0,r-max(-r,d.l));
                a=a+push*t->x;c=c+push*t->z;
                for(int i=0;i<N;i++)
                    gain[i]+=max(0.,(weights[i]*t->x-t->z)*push.h)+.02;
                changed=true;
            }
            if(!changed||!a.meets(out.x)||!c.meets(out.z))return;
            a={max(a.l,out.x.l),min(a.h,out.x.h)};
            c={max(c.l,out.z.l),min(c.h,out.z.h)};
            array<double,N> bound;
            bool useful=a.l<X.l||a.h>X.h||c.l<Z.l||c.h>Z.h;
            for(int i=0;i<N;i++){
                bound[i]=min(min(high[i],maximum(i,u,v))+gain[i],maximum(i,a,c));
                if(bound[i]>H[i])useful=true;
            }
            if(!useful)return;
            if(max(u.w(),v.w())>(v.h<0?2.f:12.f)){
                if(u.w()>v.w()){
                    float mid=(u.l+u.h)*.5f;
                    self(self,b,{u.l,mid},v);self(self,b,{mid,u.h},v);
                }else{
                    float mid=(v.l+v.h)*.5f;
                    self(self,b,u,{v.l,mid});self(self,b,u,{mid,v.h});
                }
                return;
            }
            X=hull(X,a);Z=hull(Z,c);
            for(int i=0;i<N;i++)H[i]=max(H[i],bound[i]);
        };
        for(auto &b:blocks){
            if(!x.meets(b.x)||!z.meets(b.z))continue;
            tile(tile,b,{max(x.l,b.x.l),min(x.h,b.x.h)},{max(z.l,b.z.l),min(z.h,b.z.h)});
        }
        x=X;z=Z;high=H;
        return intersect(out);
    }
    bool airborne(I y){
        if(x.l<0||z.l<0||x.h>8191||z.h>8191||(x.w()+2)*(z.w()+2)>150000)return true;
        constexpr int side=8;
        static thread_local vector<I> floors(1024*1024,nil());
        I X=nil(),Z=nil();
        for(int i=int(x.l)/side;i<=int(x.h)/side;i++)
        for(int j=int(z.l)/side;j<=int(z.h)/side;j++){
            auto &h=floors[i*1024+j];
            if(h.l>h.h){
                for(int a=i*side;a<i*side+side;a++)for(int b=j*side;b<j*side+side;b++){
                    float v=-1e6;
                    for(auto f:grid[box(a,b)].f)if(f->contains(a,b)){v=f->floor(a,b);break;}
                    h=hull(h,v);
                }
            }
            if(int(y.l)>=h.h-78.f&&y.h<=h.l)continue;
            I u(max(x.l,float(i*side)),min(x.h,float(i*side+side)));
            I v(max(z.l,float(j*side)),min(z.h,float(j*side+side)));
            if(!trim(u,v))continue;
            X=hull(X,u);Z=hull(Z,v);
        }
        return intersect({X,y,Z});
    }
};
// A single stick changes both speed and heading. As in spentExact,
// tabulate the extrema for all stick directions, granting independent
// magnitudes in [0,1]. Weight 7/8 also has a separate Rocq certificate.
// For weight w the loss is at most 1.354 + max(1.5 |cos| + w |sin|)
// + 1.01 w / 512 - w |turn| / 512, summed over the remaining updates.
struct Price {double w,rate;};
vector<Price> prices;
void initPrices(){
    for(double w:{.5,.875,1.25,2.,3.,4.,6.,10.,20.}){
        double peak=0;
        for(int a=0;a<65536;a+=16)
            peak=max(peak,1.5*abs(cs(a))+w*abs(sn(a)));
        prices.push_back({w/512.,1.35401+peak+1.01*w/512.});
    }
}
// A partial terminal landing takes an additional steering/speed update,
// but is already undone in the final position interval of the suffix.
bool accepts_chain(Case c,int lo,int top,const vector<Step>& path,I endY,
                   int lastLo,int lastHi,double speedLo,double speedHi,int extra){
    auto [j,n,id,x,X,z,Z,low,high,cells]=c;
    I y(low,high);
    Box2 p({float(x),float(X+1)},{float(z),float(Z+1)});
    for(int i=1;i<=n;i++){
        int k=n-i;
        int rem=k+extra;
        int a=max(lo-513*i,lastLo-513*rem),b=min(top+513*i,lastHi+513*rem);
        I vx=nil(),vz=nil();
        array<double,N> maxd;maxd.fill(-1e6);
        for(int t=a&~15;t<=b;t+=16){
            int delta=max({0,t-lastHi,lastLo-t-15});
            double high=min(2.86*rem,3.092*rem-7.*delta/4096);
            for(auto v:prices)high=min(high,v.rate*rem-v.w*delta);
            double low=max(-.16*rem,-1.16*rem+delta/256.);
            I speed(float(speedLo+low),float(speedHi+high));
            if(speed.l>speed.h)continue;
            I X=speed*sn(t),Z=speed*cs(t);
            vx=hull(vx,X);vz=hull(vz,Z);
            for(int r=0;r<N;r++){
                double d=weights[r]*sn(t)-cs(t);
                maxd[r]=max(maxd[r],max(speed.l*d,speed.h*d));
            }
        }
        if(vx.h<vx.l)return false;
        int index=10*(k+1);
        if(!p.intersect(path[index]))return false;
        if(!p.poll(y+60,50,path[--index]))return false;
        if(!p.poll(y+30,24,path[--index]))return false;
        for(int q=0;q<4;q++){
            y=y+vy(j,i-1)*.25f;
            p.x=p.x+vx*.25f;p.z=p.z+vz*.25f;
            for(int r=0;r<N;r++)p.high[r]+=maxd[r]*.25+.02;
            if(!p.poll(y+150,50,path[--index]))return false;
            if(!p.poll(y+30,50,path[--index]))return false;
            if(i<=5&&!p.airborne(y))return false;
        }
        assert(index==10*k);
    }
    return y.meets(endY);
}
bool accepted(Case c,int lo,int top){
    return accepts_chain(c,lo,top,suffix,rangeY,-23728,-23721,292.614,292.616,0);
}
vector<Case> tiles(Case c,int size){
    auto &t=ts[c.id];
    vector<Case> result;int sum=0;
    for(int x=c.x;x<=c.X;x+=size)for(int z=c.z;z<=c.Z;z+=size){
        Case sub{c.j,c.n,c.id,8192,0,8192,0,1e6f,-1e6f,0};
        for(int u=x;u<=c.X&&u<x+size;u++)for(int v=z;v<=c.Z&&v<z+size;v++){
            if(!t.contains(u,v))continue;
            float h=t.floor(u,v);
            if(h<c.low||h>c.high||!rangeY.meets(advance(h,c.j,c.n)))continue;
            sub.x=min(sub.x,u);sub.X=max(sub.X,u);
            sub.z=min(sub.z,v);sub.Z=max(sub.Z,v);
            sub.low=min(sub.low,h);sub.high=max(sub.high,h);
            sub.cells++;
        }
        if(sub.cells){result.push_back(sub);sum+=sub.cells;}
    }
    assert(sum==c.cells);return result;
}
using Key=tuple<int,int,int>;
using Bins=vector<pair<int,int>>;
void run(char **argv){
    setup();initPrices();
    rangeY=I(-1919.165771484375f,-1904.8060302734375f);
    for(int i=0;i<34;i++){
        lead::dx[i]=travel(true,goal,i,513*i);
        lead::dz[i]=travel(false,goal,i,513*i);
    }
    map<Key,Bins> bins,remaining;
    string line;
    ifstream in(argv[1]),angles(argv[2]),examples(argv[3]);assert(in&&angles&&examples);
    while(getline(angles,line)){
        int id,j,l,h,n;
        if(sscanf(line.c_str(),"bin %d %d %d %d %d",&id,&j,&l,&h,&n)==5)
            bins[{j,n,id}].emplace_back(l,h);
    }
    // Check the very tiles that contain the saved forward examples.
    struct Example{int x,z,yaw;bool ok;};
    map<Key,vector<Example>> byGroup;
    while(getline(examples,line)){
        int j,n,id,yaw;float x,z;
        if(sscanf(line.c_str(),"result %*d %d %d %d %f %*f %f %*f %d",&j,&n,&id,&x,&z,&yaw)!=6)continue;
        byGroup[{j,n,id}].push_back({int(x),int(z),yaw,false});
    }
    int groups=0,total=0,pass=0,alive=0;
    while(getline(in,line)){
        Case c;
        if(sscanf(line.c_str(),"cell %d %d %d %d %d %d %d %f %f %d",
          &c.j,&c.n,&c.id,&c.x,&c.X,&c.z,&c.Z,&c.low,&c.high,&c.cells)!=10)continue;
        Key key={c.j,c.n,c.id};
        if(!bins.count(key))continue;
        groups++;
        backward(c);
        auto &retained=remaining[key];
        auto &saved=byGroup[key];
        auto squares=tiles(c,16);
        for(auto [l,h]:bins[key]){
            total++;
            if(!accepted(c,l,h))continue;
            bool ok=false;
            vector<Example*> probes;
            for(auto &s:saved)for(int t:{-65536,0,65536})
                if(l<=s.yaw+t&&s.yaw+t<=h)probes.push_back(&s);
            for(Case tile:squares){
                auto contains=[&](Example *s){
                    return tile.x<=s->x&&s->x<=tile.X&&tile.z<=s->z&&s->z<=tile.Z;
                };
                if(ok&&!any_of(probes.begin(),probes.end(),contains))continue;
                if(!accepted(tile,l,h))continue;
                ok=true;
                for(auto s:probes)if(contains(s))s->ok=true;
            }
            if(!ok)continue;
            retained.emplace_back(l,h);pass++;
            printf("bin %d %d %d %d %d\n",c.id,c.j,l,h,c.n);
        }
        if(!retained.empty())alive++;
        printf("group %d %d %d %zu %zu",c.id,c.j,c.n,retained.size(),bins[key].size());
        if(!retained.empty())printf(" %d %d",retained.front().first,retained.back().second);
        puts("");fflush(stdout);
    }
    int hits=0;
    for(auto &[key,saved]:byGroup)for(auto s:saved){assert(s.ok);hits++;}
    assert(hits==4414&&groups==19&&total==757);
    printf("groups %d of %d bins %d of %d examples %d\n",alive,groups,pass,total,hits);
}
}
#ifndef PSS_LEADPROJECTION_LIBRARY
int main(int argc,char**argv){
    assert(argc==4);projection::run(argv);
}
#endif
