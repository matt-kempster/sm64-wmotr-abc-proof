// Rebuild first-quarter through fourth-quarter departures without a
// minimum arrival speed. Group numbers 0..104 always mean the old census.
#define T11_NARROW_LIBRARY
#include "t11_narrow.cpp"
namespace reopen {
using namespace sweep;
struct Bucket {
    return1512::Range r;
    int lo=INT_MAX,hi=INT_MIN;
};
using Source=vector<Record>;
using Cells=map<int,Step>;
struct Initial {
    Group g;
    Cells cells;
    int qmask=0,n=0;
    void keep(int q,Step p){
        if(p.y.h< -2930)return;
        qmask|=1<<(q-1);
        unite(g.area,p);
        for(int x=(int(p.x.l)+8192)/side;x<=(int(p.x.h)+8192)/side;x++)
        for(int z=(int(p.z.l)+8192)/side;z<=(int(p.z.h)+8192)/side;z++){
            float l=x*side-8192,r=z*side-8192;
            add(cells,x*stride+z,{clip(p.x,{l-1,l+side}),p.y,clip(p.z,{r-1,r+side})});
        }
    }
};
map<pair<int,int>,int> old;
vector<Group> groups;
void prepare(const char* path){
    link1033::affineContacts=true;
    edge1033::prepare();setupBands();envelopes();
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)inc(n,k);
    load(path);assert(batches.size()==105);
    for(auto &[tag,g]:batches){
        for(int i:g.members){
            auto &r=rowsIn[i];
            assert(old.emplace(pair{r.id,r.t},int(groups.size())).second);
        }
        groups.push_back(g);
    }
    assert(old.size()==152256);
}
void extend(const char* path){
    FILE *in=fopen(path,"r");assert(in);sweep::Row r;
    map<Tag,Group> added;
    size_t n=0;long long projected=0;
    while(fscanf(in,"%d,%d,%d,%d,%d,%lld,%lld,%f,%f,%f,%f,%f,%f",&r.id,&r.t,&r.f,&r.a,&r.u,&r.count,&r.raw,
        &r.b.x.l,&r.b.x.h,&r.b.y.l,&r.b.y.h,&r.b.z.l,&r.b.z.h)==13){
        assert(valid(r.b)&&r.b.y.h>=-2930&&r.raw==0);
        projected+=r.count;
        if(old.count({r.id,r.t})){n++;continue;}
        Tag key={r.f,(r.a+32768)/1024,int(floor(r.b.y.h/48)),r.u/5000};
        added[key].include(rowsIn.size(),r,r.b);
        rowsIn.push_back(r);
    }
    assert(feof(in)&&n==old.size());fclose(in);
    for(auto &[k,g]:added)groups.push_back(move(g));
    printf("all groups %zu projected %lld\n",groups.size(),projected);fflush(stdout);
}
Initial launch(const Group &g,const Source& starts,int width,float dv){
    map<pair<int,int>,Bucket> bins;
    for(int i:g.members){
        auto &r=rowsIn[i];auto &v=starts.at(r.id);M m=v.m;
        for(int t=v.t+1;t<=r.t;t++)assert(frame(m)>=0);
        wall(m.x,m.y+60,m.z,50,0);wall(m.x,m.y+30,m.z,24,0);
        float h;m.f=floorAt(m.x,m.y,m.z,h);
        assert(m.f==g.face&&m.a==r.a&&edge1033::first(m)==r.u);
        auto &b=bins[width?pair{int(m.x)/width,int(m.z)/width}:pair{i,0}];
        b.r.reach(m,h,r.count);
        b.lo=min(b.lo,m.a);b.hi=max(b.hi,m.a);
    }
    Initial out;
    for(auto &[k,b]:bins){
        auto &u=b.r;
        return1512::Scan s;
        bool found=false;
        auto save=[&](int q,int,Step p,I,I){
            if(p.y.h>=-2930){out.keep(q,p);found=true;}
        };
        // Split only velocity squares that can reach a drop. The first
        // pass deliberately includes all speeds from edge1033::velocity.
        set<pair<float,float>> next;
        s.onDrop=[&](int,int,Step p,I x,I z){
            if(p.y.h>=-2930)next.emplace(x.l*4,z.l*4);
        };
        s.check(g.face,u.p,u.x,u.z,8,u.ceiling,0);
        s.onDrop=save;
        for(auto [x,z]:next)
            s.check(g.face,u.p,{x,min(x+8,u.x.h)},{z,min(z+8,u.z.h)},dv,u.ceiling,0);
        if(found){
            out.n+=u.n;out.g.a=min(out.g.a,b.lo);out.g.b=max(out.g.b,b.hi);
            out.g.u=max(out.g.u,u.ceiling);
        }
    }
    return out;
}
void run(const char* archive,const char* out,int low,int high,int width,float dv,const char* more){
    if(more)extend(more);
    FILE *f=fopen(out,"wx");assert(f);
    auto cwd=filesystem::current_path();filesystem::current_path(archive);
    auto src=readStarts();filesystem::current_path(cwd);
    assert(src.size()==402571);
    high=min(high,int(groups.size()));
    for(int i=low;i<high;i++){
        auto &g=groups.at(i);
        auto a=launch(g,src,width,dv);
        printf("group %d support %d input %lld possible %d tiles %zu q %d\n",
            i,g.face,g.count,a.n,a.cells.size(),a.qmask);fflush(stdout);
        fprintf(f,"g %d %d %d %d %d %lld %zu %d %d %d %d %d %zu\n",i,g.face,g.a,g.b,g.u,g.count,
                g.members.size(),a.n,a.qmask,a.g.a,a.g.b,a.g.u,a.cells.size());
        for(auto &[k,p]:a.cells)
            fprintf(f,"c %d %.9g %.9g %.9g %.9g %.9g %.9g\n",k,p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
        fflush(f);
    }
    assert(wide==0&&!ferror(f)&&fclose(f)==0);
}
}
#ifndef REOPEN_LIBRARY
int main(int argc,char**argv){
    assert(argc==8||argc==9);
    reopen::prepare(argv[1]);
    reopen::run(argv[2],argv[3],atoi(argv[4]),atoi(argv[5]),atoi(argv[6]),atof(argv[7]),argc==9?argv[8]:nullptr);
}
#endif
