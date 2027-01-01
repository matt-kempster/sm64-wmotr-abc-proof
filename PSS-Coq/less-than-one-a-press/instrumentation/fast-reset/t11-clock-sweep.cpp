// Exhaust all 100 consecutive incoming speeds and every patch point for q85-1.
// No off-grid or independently combined initial conditions are admitted.
#define QUARTER85_LIBRARY
#include "t11_quarter85.cpp"
namespace cover {
using namespace clocktest;
Turns fixed;
struct Rect {int l,r,b,t;};
using Mask=array<array<bool,129>,513>;
vector<Rect> pack(const Mask& m,bool columns){
    vector<Rect> out;
    map<pair<int,int>,size_t> prior;
    for(int i=0;i<(columns?513:129);i++){
        auto read=[&](int j){return columns?m[i][j]:m[j][i];};
        map<pair<int,int>,size_t> next;
        int end=columns?129:513;
        for(int j=0;j<end;j++){
            if(!read(j))continue;
            int start=j;
            while(j+1<end&&read(j+1))++j;
            auto key=pair{start,j};
            if(prior.count(key)){
                auto k=next[key]=prior.at(key);
                (columns?out[k].r:out[k].t)=i;
            }else{
                next[key]=out.size();
                out.push_back(columns?Rect{i,i,start,j}:Rect{start,j,i,i});
            }
        }
        prior=next;
    }
    Mask seen{};
    for(auto c:out)for(int i=c.l;i<=c.r;i++)for(int j=c.b;j<=c.t;j++){
        assert(!seen[i][j]);seen[i][j]=true;
    }
    assert(seen==m);return out;
}
ofstream boxes,sticks;

struct Slice {
    float v;
    Mask mask{};
    int pass=0;
};
void sweep(const string& prefix){
    auto c=bridge::programs[1];
    auto t=middle::cell(268.25f);
    auto q=t;q.x-=1/64.f;q.z+=1/32.f;
    Run base{};
    assert(exitAt(q,slide303(q,c.g,1),base.m));
    for(int n=1;n<=58;n++){
        fixed[n]=s16(c.d[n]+base.m.a-flight::ref[n-1].camera);
        assert(pad.count(fixed[n]));
        assert(base.step(n,c.d[n]));
    }
    constexpr float low=268.246978759765625f;
    vector<Slice> a(100);
    for(int r=0;r<100;r++){
        a[r].v=low+r/32768.f;
        if(r)assert(a[r].v==nextafterf(a[r-1].v,INFINITY));
    }
    assert(a.back().v==268.25f);
    for(int i=-256;i<=256;i++)for(int j=-64;j<=64;j++){
        float h;
        int f=floorAt(t.x+i/16384.f,t.y,t.z+j/2048.f,h);
        assert(f==1033&&h==t.y);
    }
    #pragma omp parallel for num_threads(2) schedule(dynamic)
    for(int k=0;k<100;k++){
        Slice &s=a[k];
        for(int i=-256;i<=256;i++)for(int j=-64;j<=64;j++){
            auto works=[&](bool raw){
                bridge::Result u{};double radius;
                return bridge::test58(s.v,c,i,j,raw?&fixed:nullptr,u)&&bridge::neutral(u.r,radius);
            };
            bool yes=works(true);assert(yes==works(false));
            s.mask[i+256][j+64]=yes;s.pass+=yes;
        }
        if(k%20==0)fprintf(stderr,"completed slice %d points %d\n",k,s.pass);
    }
    ofstream out(prefix+".csv");
    out<<setprecision(17)<<"slice,speed,slide_x,slide_z,i_min,i_max,j_min,j_max,x_min,x_max,y,z_min,z_max,points\n";
    Mask common=a[0].mask;
    long long total=0;int rectcount=0;
    for(int k=0;k<100;k++){
        auto& s=a[k];
        auto rects=pack(s.mask,false),alt=pack(s.mask,true);
        if(alt.size()<rects.size())swap(rects,alt);
        for(auto b:rects){
            int count=(b.r-b.l+1)*(b.t-b.b+1);
            out<<k<<','<<s.v<<','<<s.v*sn(t.a)<<','<<s.v*cs(t.a)<<','<<b.l-256<<','<<b.r-256<<','<<b.b-64<<','<<b.t-64<<','
               <<t.x+(b.l-256)/16384.<<','<<t.x+(b.r-256)/16384.<<','<<t.y<<','
               <<t.z+(b.b-64)/2048.<<','<<t.z+(b.t-64)/2048.<<','<<count<<'\n';
        }
        int same=0;
        for(int i=0;i<513;i++)for(int j=0;j<129;j++){
            common[i][j]=common[i][j]&&s.mask[i][j];same+=common[i][j];
        }
        printf("slice %d speed %.15f pass %d rectangles %zu common %d\n",k,s.v,s.pass,rects.size(),same);
        total+=s.pass;rectcount+=rects.size();
    }
    out.close();assert(out);
    printf("total %lld of 6617700 rectangles %d\n",total,rectcount);
    auto rects=pack(common,false),alt=pack(common,true);
    if(alt.size()<rects.size())swap(rects,alt);
    for(auto r:rects)printf("common [%d,%d] [%d,%d] area %d\n",r.l-256,r.r-256,r.b-64,r.t-64,(r.r-r.l+1)*(r.t-r.b+1));
    int best=0,L=0,R=0,B=0,T=0;
    for(int i=0;i<513;i++){
        array<bool,129> good;good.fill(true);
        for(int j=i;j<513;j++){
            int start=0;
            for(int k=0;k<129;k++){
                if(!(good[k]&=common[j][k]))start=k+1;
                int size=(j-i+1)*(k-start+1);
                if(size>best){
                    best=size;
                    L=i-256;R=j-256;B=start-64;T=k-64;
                }
            }
        }
    }
    printf("best [%d,%d] [%d,%d] area %d\n",L,R,B,T,best);
}
}
int main(int argc,char**argv){
    assert(argc==3);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    cover::sweep(argv[2]);
}
