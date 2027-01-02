// Compare the documented freefall support tiles with the actual surface
// under the next ground quarter. See docs/t11-drop.md.
#define T11_FALL_LIBRARY
#include "t11_fall.cpp"
namespace drop7 {
using namespace fall1033;
struct Start {
    int id,x,z;
    float y;
};
vector<Step> takeoffs;
map<pair<int,int>,Start> starts;

void collect(){
    puts("Legacy support mask only. The backward intersections are inputs to the ground test.");
    setup();
    alt::indexBlocks();
    launch1585::build();
    constexpr int n=7;
    int hits=0, count[2]={};
    for(auto p:coarseReverse(4,n,I(n-1),depths[0],n,true)){
        if(!canDrop(p)) continue;
        assert(p.y.h<=-2264.75f && p.y.l>=-2270.55f);
        int i=takeoffs.size();
        assert(i<17); takeoffs.push_back(p);
        printf("departure %2d",i); p.show(); puts("");
        V candidates;
        for(auto u:full(full({p},60,50,2,0,0),30,24,2,0,0)){
            float b=(goal.speed.h+2.86f*n+1.f)*.25f+.05f;
            u.x=u.x+I(-b,b); u.z=u.z+I(-b,b); insert(candidates,u);
        }
        auto before=full(full(candidates,30,24,2,0,0),60,50,2,0,0);
        for(auto u:before)insert(candidates,u);
        for(auto s:candidates)for(const auto& t:tiles){
            auto b=cut(s,t.b);
            if(!valid(b))continue;
            ++hits;
            for(int x=int(b.x.l);x<=int(b.x.h);++x)
            for(int z=int(b.z.l);z<=int(b.z.h);++z){
                if(!ts[t.id].contains(x,z))continue;
                float y=ts[t.id].floor(x,z),h;
                if(y<b.y.l||y>b.y.h||floorAt(x,y,z,h)!=t.id)continue;
                assert(h==y && (t.id==1507 || t.id==1508));
                auto r=starts.emplace(make_pair(x,z),Start{t.id,x,z,y});
                assert(r.first->second.id==t.id);
                if(r.second) ++count[t.id-1507];
            }
        }
    }
    printf("intersections %d; columns 1507 %d 1508 %d\n",hits,count[0],count[1]);
    assert(takeoffs.size()==17&&hits==966&&count[0]==17225&&count[1]==8716);
}
// Interval forward pass. A column can cross more than one block; keeping
// all of them only enlarges the result. The forward check drops the
// requirement that the successor be inside a particular flight region.
V probe(const V& v,int up,int r){
    V out;
    const Step world={{-8192,8192},0,{-8192,8192}};
    for(auto p:v){
        for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
        for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
            bool clear=true;
            twin::Side paths[128];
            auto k=hits({p.x,p.y+up,p.z},r,grid[i+dim*j].w,world,paths,clear);
            assert(k>=0);
            if(clear)insert(out,p);
            for(int m=0;m<k;m++)insert(out,{paths[m].x,p.y,paths[m].z});
        }
    }
    return out;
}


// The support band is narrow enough to keep an exact floor table per
// truncated Y. Only the first statically selected floor matters.
struct TileLow {
    float h=1e6;
    int x=0,z=0,f=0;
    void save(float H,int X,int Z,int F) {
        if(H<h){h=H;x=X;z=Z;f=F;}
    }
};
constexpr int w=8;
map<tuple<int,int,int>,TileLow> cache;
const TileLow &low(int x,int y,int z){
    auto [it,added]=cache.try_emplace(make_tuple(x,y,z));
    if(added)for(int i=x;i<x+w;i++)for(int j=z;j<z+w;j++){
        float h;
        int f=floorAt(i,y,j,h);if(f)it->second.save(h,i,j,f);
    }
    return it->second;
}
struct Limit{
    float h=-1e6f;
    int i=0,j=0,x=0,z=0,f=0;
    void test(Start u,float y,int X,int Z,int F){
        if(u.y-y>h){h=u.y-y;i=u.x;j=u.z;x=X;z=Z;f=F;}
    }
    void show(){
        printf(" drop <= %.9f start (%d,%d) target (%d,%d) f%d\n",h,i,j,x,z,f);
    }
};
// For a Y interval, take the lowest accepted floor at its lower end.
// When Y increases and another triangle takes priority, that triangle
// must be higher than every one already eligible at the lower Y.
bool check(Step p,Start u,Limit &l){
    int x1=p.x.l,x2=p.x.h,z1=p.z.l,z2=p.z.h;
    for(int x=x1&~(w-1);x<=x2;x+=w)for(int z=z1&~(w-1);z<=z2;z+=w){
        auto& m=low(x,int(p.y.l),z);
        if(u.y-m.h<=l.h && !(u.y>m.h+100.f)) continue;
        if(m.x>=x1&&m.x<=x2&&m.z>=z1&&m.z<=z2){
            if(u.y>m.h+100.f)return false;
            l.test(u,m.h,m.x,m.z,m.f);
        }else{
            for(int i=max(x,x1);i<=min(x+w-1,x2);i++)
            for(int j=max(z,z1);j<=min(z+w-1,z2);j++){
                float h;int f=floorAt(i,p.y.l,j,h);
                if(!f)continue;
                if(u.y>h+100.f)return false;
                l.test(u,h,i,j,f);
            }
        }
    }
    return true;
}
float dist(I a){
    return max(0.f,max(a.l,-a.h));
}
bool test(Start u,Step pre,I dx,I dz,int mode,Limit& l){
    if(mode>=2){
        if(double(dist(dx))*dist(dx)+double(dist(dz))*dist(dz)>72.57*72.57)return true;
        // A positive forward slide can point perpendicular to Mario.
        // Retain even a small backwards component after rounding.
        const double most=double(dx.l)*sn(goal.a0)+double(dz.h)*cs(goal.a0);
        if(most < -.5)return true;
    }
    Step dest={pre.x+dx,pre.y,pre.z+dz};
    bool split=max(dx.w(),dz.w())>14;
    if(!split)for(auto p:probe(probe({dest},30,24),60,50))
        if(!check(p,u,l)){split=true;break;}
    if(!split)return true;
    bool byX=dx.w()>dz.w();
    I a=byX?dx:dz;
    if(a.w()<.012f)return false;
    float m=(a.l+a.h)/2;
    for(auto b:{I(a.l,m),I(m,a.h)})if(!test(u,pre,byX?b:dx,byX?dz:b,mode,l))return false;
    return true;
}
void sweep(int mode){
    int count[2]={};
    Limit l[2];
    // 0: Aligned motion on the original floor without a body correction.
    // 1: Allow any west/south travel within the previous component bounds.
    // 2: Allow any displacement in the forward half-disk, with slack.
    // 3: As in 2, also permit Y up to the top of the flight's height band.
    I speed(266.8f,289.2f);
    const int a=goal.a0;
    assert(sn(a)<0 && cs(a)>0);
    for(int j=a;j<=goal.a1;++j) assert(sn(j)==sn(a)&&cs(j)==cs(a));
    for(auto [k,u]:starts){
        I y=u.y;
        if(mode==3){y={u.y,-2264.75f};u.y=y.h;}
        V v={{span(u.x),y,span(u.z)}};
        if(mode==1)for(auto p:probe(probe(v,60,50),30,24))insert(v,p);
        if(mode>=2)v=probe(probe(v,60,50),30,24);
        bool ok=true;
        for(auto& p:v){
            float m=ts[u.id].y;
            I lateral(-10,10);
            auto d=[&](I q){return q*.25f*m+I(-.002f,.002f);};
            I dx=d(speed*sn(a)+lateral*cs(a));
            I dz=d(speed*cs(a)+lateral*(-sn(a)));
            if(mode==1){dx={-72.56f,.001f};dz={-.001f,72.56f};}
            if(mode>=2){dx={-72.56f,72.56f};dz=dx;}
            if(!test(u,p,dx,dz,mode,l[u.id-1507])){ok=false;break;}
        }
        if(!ok)count[u.id-1507]++;
    }
    printf("mode %d\n",mode);
    for(int f:{0,1}){
        printf("  floor %d unresolved %d",1507+f,count[f]);l[f].show();
    }
    fflush(stdout);
    assert(!count[0]&&!count[1]);
}
// Compressed lossless support mask. Z endpoints are inclusive.
void mask(const char* path){
    ofstream out(path);assert(out);
    out<<"floor,x,z_first,z_last\n";
    int f=0,x=0,a=0,z=0,n=0;
    auto emit=[&]{
        if(!f)return;
        out<<f<<","<<x<<","<<a<<","<<z<<"\n";
        n+=z-a+1;
    };
    for(auto [key,u]:starts){
        if(u.x!=x||u.id!=f||u.z!=z+1){emit();x=u.x;f=u.id;a=u.z;}
        z=u.z;
    }
    emit(); out.close();
    assert(out && n==25941);
}
}
#ifndef T11_DROP_LIBRARY
int main(int argc,char** argv){
    assert(argc<=2);
    drop7::collect();
    if(argc==2)drop7::mask(argv[1]);
    for(auto m:{0,1,2,3})drop7::sweep(m);
    puts("Required aligned drops over 100 units: 0 of 25941 columns.");
}
#endif
