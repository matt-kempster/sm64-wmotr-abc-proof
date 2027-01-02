// Last supported ground quarter for the ordinary freefall timings surviving
// the six-movement suffix check. The grid tuples are overlapping enclosures.
#define T11_DROP_LIBRARY
#include "t11_drop.cpp"
namespace sources {
using namespace fall1033;
struct Clock {
    int n,q,d;
    I height() const {
        const int quarters=4*(n-1)+q;
        float fall=0;
        for(int j=0;j<quarters;++j)fall+=min(float(j/4),18.75f);
        float slack=.002f*quarters;
        return goal.goal.y-depths[d]+fall+I(-slack,slack);
    }
    float bound() const {return (goal.speed.h+2.86f*n+1.f)*.25f/.98f+.05f;}
    string tag() const {return to_string(n)+","+to_string(q)+","+to_string(int(depths[d].l));}
};
vector<Clock> clocks(const string& filename){
    ifstream f(filename);assert(f);
    vector<Clock> clocks;
    string row;int expected=7;
    while(getline(f,row)){
        if(row.find(" / ")==string::npos)continue;
        istringstream ss(row);
        int n; if(!(ss>>n))continue;
        assert(n==expected++);
        for(int q=1;q<=4;q++){
            char sep;assert(ss>>sep&&sep=='/');
            for(int d=0;d<4;d++){
                int hit;assert(ss>>hit);
                if(!hit){
                    assert(d<2&&n>=8&&n<=25);
                    clocks.push_back({n,q,d});
                }
            }
        }
    }
    assert(expected==26&&clocks.size()==134);
    return clocks;
}

void header(ofstream& out){
    assert(out);
    out<<setprecision(9)<<"n,q,depth,id,xlo,xhi,ylo,yhi,zlo,zhi\n";
}
void writeBox(ofstream& out,Clock c,int id,Step a){
    out<<c.tag()<<","<<id<<","<<a.x.l<<","<<a.x.h<<","<<a.y.l<<","<<a.y.h<<","<<a.z.l<<","<<a.z.h<<"\n";
}
void intersect(Step p,int up,int r,V& out){
    crop(p);if(!valid(p))return; // This calculation requires in-bounds quarters.
    Step world={{-8192,8192},0,{-8192,8192}};
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++){
        auto clipCell=[](I a,int k){float u=(k<<bits)-8192;return clip(a,{u-1,u+(1<<bits)});};
        Step t={clipCell(p.x,i),p.y,clipCell(p.z,j)};
        if(!valid(t))continue;
        Side paths[128];
        bool clear=true;
        int n=hits({t.x,t.y+up,t.z},r,grid[i+j*dim].w,world,paths,clear);
        if(n<0){pushBox(t,up,r);insert(out,t);continue;}
        if(clear)insert(out,t);
        for(int k=0;k<n;k++)insert(out,{paths[k].x,t.y,paths[k].z});
    }
}
V probes(V in,int up,int radius){
    V out;for(auto u:in)intersect(u,up,radius,out);return out;
}
using Air=map<string,V>;
Air loadAir(const string& file){
    ifstream in(file);assert(in);
    string s;getline(in,s);assert(s=="n,q,depth,box,xlo,xhi,ylo,yhi,zlo,zhi");
    Air a;
    while(getline(in,s)){
        replace(s.begin(),s.end(),',',' ');
        istringstream row(s);
        int n,q,d,b;
        Step x=none;
        assert(row>>n>>q>>d>>b>>x.x.l>>x.x.h>>x.y.l>>x.y.h>>x.z.l>>x.z.h);
        assert(valid(x)&&(d==0||d==14));
        Clock c{n,q,d?1:0};
        auto& t=a[c.tag()];
        assert(b==int(t.size()));
        t.push_back(x);
    }
    return a;
}
V eligible(const V& s,const V& air){
    V out;
    for(auto p:s)for(auto r:air)insert(out,cut(p,r));
    return out;
}
// Given a support subcolumn, try any intended step in this displacement
// box. The body corrections, when used, precede the ground movement.
V steer(Step p,Vec dir){
    V starts={p};
    for(auto s:probes(probes({p},60,50),30,24))insert(starts,s);
    for(auto& s:starts){s.x=s.x+dir.x;s.z=s.z+dir.z;}
    return probes(probes(starts,30,24),60,50);
}
// Keep a whole position interval if the lowest floor allows any >100
// step in the tile. A query at greater Y can add higher surfaces only.
V pass(const V& in){
    V out;
    for(auto p:in){
        assert(p.y.w()<50);
        Step keep=none;
        constexpr int w=drop7::w;
        for(int x=int(p.x.l)&~(w-1);x<=int(p.x.h);x+=w)
        for(int z=int(p.z.l)&~(w-1);z<=int(p.z.h);z+=w){
            if(!(p.y.h>drop7::low(x,int(p.y.l),z).h+100.f))continue;
            for(int a=max(x,int(p.x.l));a<=min(x+w-1,int(p.x.h));++a)
            for(int b=max(z,int(p.z.l));b<=min(z+w-1,int(p.z.h));++b){
                float h;
                if(floorAt(a,p.y.l,b,h)&&p.y.h>h+100.f)
                    unite(keep,cut(p,{span(a),p.y,span(b)}));
            }
        }
        if(valid(keep))insert(out,keep);
    }
    return out;
}
// Clipping the optional body probes may change the surface whose
// normal scales the last horizontal step. Include every static floor
// whose X,Z bounds meet that body position, and the original normal.
I normalRange(Step p,int id){
    I m=ts[id].y;
    for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
    for(int j=cell(int(p.z.l));j<=cell(int(p.z.h));j++)
    for(auto t:grid[i+j*dim].f){
        I x=t->v[0].x,z=t->v[0].z;
        for(auto a:t->v){x=hull(x,a.x);z=hull(z,a.z);}
        if(x.meets({float(int(p.x.l)),float(int(p.x.h))})&&
           z.meets({float(int(p.z.l)),float(int(p.z.h))}))m=hull(m,t->y);
    }
    return m;
}
V aligned(Clock c,int id,Step p,const V& air){
    V starts={p};
    for(auto s:probes(probes({p},60,50),30,24))insert(starts,s);
    Vec d=motion(c.n);
    d.x=airprobe::product(d.x,{1,1.021f});
    d.z=airprobe::product(d.z,{1,1.021f});
    for(auto& s:starts){
        I m=normalRange(s,id);
        s.x=s.x+airprobe::product(d.x,m)+I(-.002f,.002f);
        s.z=s.z+airprobe::product(d.z,m)+I(-.002f,.002f);
    }
    return pass(eligible(probes(probes(starts,30,24),60,50),air));
}

// Partition only the support tiles flagged by the more permissive pass.
// A queried triangle never has to be the top one unless it can be reached
// from above. Any candidate that survives remains a projection.
map<int,Step> columns(int id,Step p){
    map<int,Step> t;
    for(int x=int(p.x.l);x<=int(p.x.h);++x)
    for(int z=int(p.z.l);z<=int(p.z.h);++z){
        if(!ts[id].contains(x,z))continue;
        float y=ts[id].floor(x,z),h;
        if(y<p.y.l||y>p.y.h||floorAt(x,y,z,h)!=id)continue;
        assert(y==h);
        int i=((x+8192)/4)*4096+(z+8192)/4;
        auto it=t.emplace(i,none);
        unite(it.first->second,cut(p,{span(x),I(y),span(z)}));
    }
    return t;
}
// Split possible intended positions at the wall seam. This matters even
// for narrow velocity ranges. A miss allowed on one side of a joint
// cannot serve as a license to miss on the other side.
void seam(Step p,const V& air,Step& result){
    auto hits=pass(eligible(probes(probes({p},30,24),60,50),air));
    if(hits.empty())return;
    Step q=p;
    I *a=&p.x,*b=&q.x;
    if(p.z.w()>a->w()){a=&p.z;b=&q.z;}
    if(p.y.w()>a->w()){a=&p.y;b=&q.y;}
    if(a->w()<=.125f){unite(result,hull(hits));return;}
    float m=(a->l+a->h)*.5f;
    assert(m>a->l&&m<a->h);
    a->h=m;b->l=m;
    seam(p,air,result);seam(q,air,result);
}
// Grant a whole disk of directions. The only initial restriction on a
// positive slide is a forward component, including the perpendicular case
// and ample angle slack. A candidate must still have enough actual speed.
void angle(Clock c,const V& starts,const V& air,Vec d,double lo,Step& good,double& side){
    const double a=sn(goal.a0),b=cs(goal.a0);
    auto sq=[](double z){return z*z;};
    auto top=[](I v){return max(fabs(v.l),fabs(v.h));};
    double r=c.bound();
    if(sq(drop7::dist(d.x))+sq(drop7::dist(d.z))>r*r)return;
    if(sq(top(d.x))+sq(top(d.z))<lo*lo)return;
    if(d.x.l*a+d.z.h*b < -.5)return;
    I t=d.x*cs(goal.a0)+d.z*(-sn(goal.a0));
    double low=drop7::dist(t)*4;
    if(low>=side)return;
    V moved=starts;
    for(auto& p:moved){p.x=p.x+d.x;p.z=p.z+d.z;}
    auto hits=pass(eligible(probes(probes(moved,30,24),60,50),air));
    if(hits.empty())return;
    if(max(d.x.w(),d.z.w())<=1.25f){
        Step witness=none;
        for(auto p:moved)seam(p,air,witness);
        if(valid(witness)){side=low;good=witness;}
        return;
    }
    I v=d.x.w()>d.z.w()?d.x:d.z;
    float h=(v.h+v.l)*.5f;
    for(auto m:{I(v.l,h),I(h,v.h)}){
        Vec e=d;
        if(d.x.w()>d.z.w())e.x=m;else e.z=m;
        angle(c,starts,air,e,lo,good,side);
    }
}
void oblique(Clock c,int id,Step p,const V& air,Vec any,Step& good,double& side){
    V starts={p};
    for(auto s:probes(probes({p},60,50),30,24))insert(starts,s);
    double m=1.;
    for(auto s:starts)m=min(m,double(normalRange(s,id).l));
    double lo=(goal.speed.l-.16*c.n-1.)*.25*m-.05;
    angle(c,starts,air,any,max(0.,lo),good,side);
}
void combine(Clock c,const V& air,const vector<Tile>& loose,ofstream& file){
    int coarse=0,exact=0,fine=0,aimed=0;
    set<int> ids;
    Step surviving=none;
    auto lim=c.bound();
    Vec dir={I(-lim,.001f),I(-.001f,lim)};
    double side=1e6; Step out=none;
    Vec any={I(-lim,lim),I(-lim,lim)};
    for(auto [id,p]:loose){
        if(!pass(eligible(steer(p,any),air)).empty())
            for(auto [_,sub]:columns(id,p))oblique(c,id,sub,air,any,out,side);
        V hits=eligible(steer(p,dir),air);
        if(hits.empty())continue;
        coarse++;
        if(pass(hits).empty())continue;
        exact++;
        for(auto [_,sub]:columns(id,p)){
            if(pass(eligible(steer(sub,dir),air)).empty())continue;
            ++fine;
            for(auto h:aligned(c,id,sub,air)){
                ids.insert(id);unite(surviving,h);aimed++;
                writeBox(file,c,id,h);
            }
        }
    }
    printf(" air %zu loose %zu west %d drop %d fine %d",air.size(),loose.size(),coarse,exact,fine);
    printf(" aligned %d",aimed);
    printf(" oblique %d",int(side<1e6));
    if(side<1e6){printf(" diagnostic side %.3f",side);out.show();}
    if(aimed){printf(" supports");for(auto id:ids)printf(" %d",id);surviving.show();}
}

void check(const string& timings,const string& dest,const string& airborne){
    Air a=(airborne.empty()?Air{}:loadAir(airborne));
    ofstream fine(dest+"/fine.csv");header(fine);
    setup();alt::indexBlocks();launch1585::build();
    const auto cases=clocks(timings);
    if(airborne.empty())puts("Ground only. No backward air table joined.");
    else{
        assert(!a.empty());
        set<string> keys;
        for(auto c:cases)keys.insert(c.tag());
        for(auto& [key,v]:a)assert(keys.count(key));
    }
    ofstream pre(dest+"/pre.csv"),post(dest+"/post.csv");header(pre);header(post);
    for(Clock c:cases){
        auto h=c.height();int count=0,kept=0;
        const auto& air=a[c.tag()];
        vector<Tile> loose;
        for(auto [id,p]:tiles){
            p.y=clip(p.y,h); if(!valid(p))continue;
            writeBox(pre,c,id,p); ++count;
            bool ok=false;
            float lim=c.bound();
            auto pushed=steer(p,{I(-lim,lim),I(-lim,lim)});
            for(auto s:pushed){
                auto t=drop(s);
                if(valid(t)){
                    if(!ok)for(auto r:air)if(valid(cut(t,r))){ok=true;loose.push_back({id,p});break;}
                    writeBox(post,c,id,t);++kept;
                }
            }
        }
        printf("%s height [%.8f,%.8f] pre %d post %d",c.tag().c_str(),h.l,h.h,count,kept);
        if(!airborne.empty())combine(c,air,loose,fine);
        puts("");fflush(stdout);pre.flush();post.flush();
    }
    pre.close();post.close();fine.close();assert(pre&&post&&fine);
}
}
#ifndef T11_SOURCES_LIBRARY
int main(int argc,char** argv){
    if(argc!=4&&argc!=3){
        fputs("Usage: t11_sources <t11-join.txt> <directory> [t11-departures.csv]\n",stderr);
        return 2;
    }
    sources::check(argv[1],argv[2],argc==4?argv[3]:"");
}
#endif
