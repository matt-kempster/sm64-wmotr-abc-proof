// Necessary tests from each departure with a new intermediate grounded slide.
#ifndef RAIL_SUPPORT_TILE
#define RAIL_SUPPORT_TILE 64
#endif
#define RAIL_ALL_LIBRARY
#include "rail_all.cpp"
namespace sweep {
using namespace allRail;
struct Row {
    int id,t,f,a,u;
    long long count,raw;
    Step b=late::none;
};
vector<Row> read(const char* file){
    FILE *in=fopen(file,"r");assert(in);Row r;vector<Row> v;
    while(fscanf(in,"%d,%d,%d,%d,%d,%lld,%lld,%f,%f,%f,%f,%f,%f",&r.id,&r.t,&r.f,&r.a,&r.u,&r.count,&r.raw,
        &r.b.x.l,&r.b.x.h,&r.b.y.l,&r.b.y.h,&r.b.z.l,&r.b.z.h)==13){
        assert(valid(r.b)&&r.b.y.h>=-2930&&r.b.y.h<=-325&&r.raw==0);v.push_back(r);
    }
    assert(feof(in)&&v.size()==357297);fclose(in);return v;
}
struct Target{
    int left,right,speed;
    I y;
    int turn(int a,int b) const {
        int k=65536;
        for(int i=-1;i<=1;i++)k=min(k,gap(a,b,left+i*65536,right+i*65536));
        return max(0,k-1024);
    }
};
Target full={-14322,-13298,300500,{-2358,-2266}};
Target tight={-13872,-13857,301079,{-2347.32f,-2347.31f}};
float dy(int f,int j){return max(-18.75f,min(9.375f,.5f*f)-(j-1));}
I shift(int f,int j){
    float d=dy(f,j),v=0;
    for(int i=1;i<j;i++)v+=4*dy(f,i);
    return I(v+min(4*d,d)-.25f,v+max(4*d,d)+81.25f);
}
vector<I> reach(31,late::empty);
int byHeight[9000];
void setupBands(){
    for(int n=2;n<=30;n++){
        reach[n]=late::empty;
        for(int b=1;b<n;b++)reach[n]=hull(reach[n],shift(0,b)+shift(b,n-b));
        assert(reach[n].h<=166&&reach[n].l>=-1426);
    }
    for(auto &t:tiles){
        auto &f=ts[t.id];
        int i=max(0,int(floor(t.b.y.l))+8192);
        if(i<9000)byHeight[i]=max(byHeight[i],250+ground1033::milli(10.f*sqrtf(f.x*f.x+f.z*f.z)));
    }
    for(int i=1;i<9000;i++)byHeight[i]=max(byHeight[i],byHeight[i-1]);
    assert(byHeight[8999]<=10500);
}
// For a given arrival height on landing L, take the best possible grade
// after the body pushes, and the longest remaining duration from that height.
int bestGrade(float y){return byHeight[min(8999,max(0,int(ceil(y+80))+8192))];}
int second(float y,const Target &g){
    for(int m=30;m>=2;m--)if(y+238+reach[m].h>=g.y.l)return m;
    return 0;
}
struct Allowance{int n,g;};
vector<Allowance> pre[4000];
void envelopes(){
    for(int i=0;i<4000;i++){
        int Y=i-3000;
        int g[61]={};
        for(int t=2;t<=30;t++){
            float y=Y+reach[t].h;
            int m=second(y,full);
            if(m)g[t+m]=max(g[t+m],bestGrade(y));
        }
        int maxg=0;
        for(int j=60;j>0;j--)if(g[j]>maxg){
            maxg=g[j];pre[i].push_back({j,g[j]});
        }
    }
}
struct Group{
    int a=100000,b=-100000,u=0,face=0;
    Step area=late::none;
    long long count=0;
    vector<int> members;
    void include(int i,const Row &r,Step p){
        a=min(a,r.a);b=max(b,r.a);u=max(u,r.u);face=r.f;count+=r.count;
        unite(area,p);members.push_back(i);
    }
};
using Tag=tuple<int,int,int,int>;
map<Tag,Group> batches;
vector<Row> rowsIn;
map<int,array<long long,6>> countBy;
void load(const char* path){
    rowsIn=read(path);
    int totals=0;long long records=0;
    for(int j=0;j<int(rowsIn.size());j++){
        auto &r=rowsIn[j];auto &v=countBy[r.f];
        v[0]+=r.count;
        int k=angle(r.a);
        assert(k==full.turn(r.a,r.a));
        auto permits=[&](float y){
            if(y< -2930)return false;
            assert(y<=-325);
            for(auto [n,g]:pre[int(ceil(y))+3000])if(r.u+inc(n,k)+g>=full.speed)return true;
            return false;
        };
        if(!permits(r.b.y.h))continue;
        v[1]+=r.count;
        Step box=late::none;
        selectFloor(r.b,[&](Step s,I,int,int,Step drop){
            Step p=launch1585::cut(s,drop);
            if(valid(p)&&permits(p.y.h))unite(box,p);
        });
        if(!valid(box))continue;
        v[2]+=r.count;
        totals++;records+=r.count;
        Tag key={r.f,(r.a+32768)/1024,int(floor(box.y.h/48)),r.u/5000};
        batches[key].include(j,r,box);
    }
    printf("Remaining %d projected %lld batches %zu\n",totals,records,batches.size());fflush(stdout);
}
int payoff(int n,int k){
    return k>513*n?-1000000:budget[n][k];
}
struct Arrival{
    int peak=0,gain=0,low=100000,high=-100000;
    I x=late::empty,z=late::empty;
    bool ok()const{return low<=high;}
};
Arrival plan(const Group &g,int t,int m,int id,const Target &goal,int left,int right){
    Arrival result;
    int a=max(left,g.a-512-t*513),b=min(right,g.b+512+t*513);
    for(int l=(a&~255);l<=b;l+=256){
        int h=l+255;
        int before=max(0,gap(g.a,g.b,l,h)-512);
        int after=max(0,min({gap(l,h,goal.left,goal.right),
              gap(l,h,goal.left-65536,goal.right-65536),
              gap(l,h,goal.left+65536,goal.right+65536)})-512);
        if(before>513*t||after>513*m)continue;
        int v=g.u+payoff(t,before);
        int w=payoff(m,after);
        if(v+w+10500<goal.speed)continue;
        Angle cone{l,h,v,late::empty,late::empty};
        for(int j=l;j<=h;j+=16){cone.x=hull(cone.x,sn(j));cone.z=hull(cone.z,cs(j));}
        auto law=slide(id,cone);
        if(law.cap+w<goal.speed)continue;
        result.low=min(result.low,l);result.high=max(result.high,h);
        result.peak=max(result.peak,law.cap);result.gain=max(result.gain,law.cap-v);
        result.x=hull(result.x,law.x);result.z=hull(result.z,law.z);
    }
    return result;
}
struct Speed{
    int a,b;
    I s=0;
    Move d;
};
// Use the launch direction and the remaining turn to the rail on
// the same update. Unwrap the final yaw in both possible directions.
Speed motion(const Group &g,int tick,int last,bool secondLeg,const Target &goal,int bonus,
             bool arrivingAtSlide=false){
    int turn=512+tick*513;
    int after=(secondLeg?0:512)+(last-tick)*513;
    int a=g.a-turn,b=g.b+turn;
    I x=late::empty,z=late::empty;
    int left=100000,right=-100000;
    float l=secondLeg&&!arrivingAtSlide?295:280;
    float h=.001f*g.u+.16f*tick+.01f;
    for(int m:{-65536,0,65536}){
        int begin=max(a,goal.left+m-after),end=min(b,goal.right+m+after);
        if(begin>end)continue;
        for(int b0=(begin&~15);b0<=end;b0+=16){
            int b1=b0+15;
            int before=max(0,gap(g.a,g.b,b0,b1)-512);
            int rest=max(0,gap(b0,b1,goal.left+m,goal.right+m)-(secondLeg?0:512));
            int v=g.u+payoff(tick,before),tail=payoff(last-tick,rest);
            if(v+tail+bonus<goal.speed)continue;
            left=min(left,b0);right=max(right,b1);
            I speed(max(l,(goal.speed-bonus-tail)*.001f-.005f),min(h,v*.001f+.005f));
            if(speed.l>speed.h)continue;
            x=hull(x,speed*sn(b0));z=hull(z,speed*cs(b0));
        }
    }
    return {left,right,{l,h},{x*.25f+I(-.002f,.002f),z*.25f+I(-.002f,.002f)}};
}

// Retain each tile and its Y interval separately during flight.
struct Field{
    vector<Step> p=vector<Step>(stride*stride,late::none);
    vector<int> ids;
    void clear(){for(int k:ids)p[k]=late::none;ids.clear();}
    void addCell(int k,Step b){
        if(!valid(b))return;
        if(!valid(p[k]))ids.push_back(k);
        unite(p[k],b);
    }
    void store(Step a){
        crop(a);if(!valid(a))return;
        for(int x=(int(a.x.l)+8192)/side;x<=(int(a.x.h)+8192)/side;x++)
        for(int z=(int(a.z.l)+8192)/side;z<=(int(a.z.h)+8192)/side;z++){
            float l=x*side-8192,r=z*side-8192;
            addCell(x*stride+z,{clip(a.x,{l-1,l+side}),a.y,clip(a.z,{r-1,r+side})});
        }
    }
    void join(const Field &a){
        for(int k:a.ids)addCell(k,a.p[k]);
    }
    void swap(Field &b){ids.swap(b.ids);p.swap(b.p);}
};

void probeField(Field &s,Field &tmp,int up,int radius){
    tmp.clear();
    for(int k:s.ids)wallPass(s.p[k],up,radius,[&](Step a){tmp.store(a);});
    s.swap(tmp);
}
template<class F>void evolve(Field &s,Field &tmp,Move d,float vy,int bottom,F landing){
    if(d.x.l>d.x.h){s.clear();return;}
    probeField(s,tmp,60,50);probeField(s,tmp,30,24);
    for(int q=1;q<=4&&!s.ids.empty();q++){
        tmp.clear();
        for(int k:s.ids){
            auto &a=s.p[k];
            Step w{a.x+d.x,a.y+vy+I(-.002f,.002f),a.z+d.z};
            wallPass(w,150,50,[&](Step b){wallPass(b,30,50,[&](Step c){
                selectFloor(c,[&](Step p,I h,int id,int key,Step){
                    if(p.y.l<=h.h&&h.h>=bottom){
                        Step j=p;j.y=clip(h,p.y+I(0,81));
                        if(valid(j))landing(j,id,key);
                    }
                    if(p.y.h>h.l&&(vy>0.f||p.y.h>=bottom-82)){
                        p.y.l=max(p.y.l,h.l);tmp.addCell(key,p);
                    }
                });
            });});
        }
        s.swap(tmp);
    }
}
// Keep the arrival plan with the selected slope until leaving the
// ground. At each further supported quarter use the new floor normal.
struct Release {
    Group g;
    map<int,Step> parts;
    void keep(Arrival v,Step p,int key){
        if(!valid(p)||p.y.h< -2524)return;
        g.a=min(g.a,v.low);g.b=max(g.b,v.high);g.u=max(g.u,v.peak);
        unite(g.area,p);add(parts,key,p);
    }
};
void groundStep(const Group &g,int t,const map<int,Step> &landing,Release &d,int left,int right){
    map<pair<int,int>,Step> post;
    for(auto &[k,v]:landing){
        pollBody(v,[&](Step p){selectFloor(p,[&](Step s,I,int id,int j,Step){
            add(post,make_pair(id,j),s);
        });});
    }
    map<pair<int,int>,Arrival> plans;
    for(auto &[key,u]:post){
        auto [id,tile]=key;
        int m=second(u.y.h,full);
        if(!m)continue;
        auto it=plans.try_emplace(make_pair(id,m));
        auto &v=it.first->second;
        if(it.second)v=plan(g,t,m,id,full,left,right);
        if(!v.ok())continue;
        map<pair<int,int>,Step> cur;
        cur.emplace(key,u);
        for(int q=1;q<=4&&!cur.empty();q++){
            map<pair<int,int>,Step> next;
            for(auto &[j,s]:cur){
                float norm=ts[j.first].y;
                Step p{s.x+slack(v.x*norm,.002f),s.y,s.z+slack(v.z*norm,.002f)};
                wallPass(p,30,24,[&](Step a){wallPass(a,60,50,[&](Step b){
                    selectFloor(b,[&](Step c,I h,int id2,int k,Step drop){
                        if(c.y.h>h.l+100.f)d.keep(v,launch1585::cut(c,drop),k);
                        if(q==4||c.y.l>h.h+100.f)return;
                        c.y=clip(h,c.y+I(-100.01f,79.01f));
                        if(c.y.h+80*(3-q)>=-2524)add(next,make_pair(id2,k),c);
                    });
                });});
            }
            cur.swap(next);
        }
    }
}
int maxAfter(int f,float height){
    for(int n=30-f;n>0;n--)if(height+shift(f,n).h>=full.y.l)return n;
    return 0;
}
struct Pick{int t=0,lo=0,hi=0,u=0,f=0,n=0;};
struct Report{
    Pick broad,measured;
    int stage=0,bounce=0,land=0,drop=0;
    int latest=0,earliest=31,fast=61;
};
struct Engine{
    bool refine;
    Field s,tmp,p,b;
    vector<map<int,Step>> lands=vector<map<int,Step>>(31);

// Recompute the remaining turn when there is too little height to
// use the full timer. Allow each qualifying rebound every final quarter.
void secondLeg(Release &d,Report &r,int t,bool narrow){
    Target goal=narrow?tight:full;
    auto &match=narrow?r.measured:r.broad;
    Group &g=d.g;
    if(d.parts.empty())return;
    r.stage=max(r.stage,3);r.drop+=d.parts.size();
    int cap=30;
    while(cap>=2&&g.area.y.h+reach[cap].h<goal.y.l)--cap;
    int needTurn=max(0,min({gap(g.a,g.b,goal.left,goal.right),
        gap(g.a,g.b,goal.left-65536,goal.right-65536),
        gap(g.a,g.b,goal.left+65536,goal.right+65536)})-512);
    while(cap>=2){
        if(g.u+payoff(cap,needTurn)<goal.speed)return;
        int next=0;
        s.clear();
        for(auto &[key,q]:d.parts)s.addCell(key,q);
        for(int f=1;f<cap&&!s.ids.empty();f++){
            p.clear();int longest=0;
            auto v=motion(g,f,cap,true,goal,0);
            evolve(s,tmp,v.d,dy(0,f),-2636,[&](Step u,int id,int key){
                if(ts[id].y<.9848077f)return;
                int n=min(cap-f,maxAfter(f,u.y.h));
                if(!n||g.u+payoff(f+n,needTurn)<goal.speed)return;
                r.stage=max(4,r.stage);
                p.addCell(key,u);longest=max(longest,n);
            });
            if(p.ids.empty())continue;
            next=max(next,f+longest);
            for(int j=1;j<=longest&&!p.ids.empty();j++){
                auto w=motion(g,f+j,f+longest,true,goal,0);
                bool score=g.u+payoff(f+j,needTurn)>=goal.speed;
                evolve(p,tmp,w.d,dy(f,j),-2358,[&](Step u,int id,int){
                    if(!score||id!=1033)return;
                    if(narrow&&(!u.x.meets({691.14f,691.26f})||!u.z.meets({-5777.92f,-5777.85f})||!u.y.meets(goal.y)))return;
                    match={t,g.a,g.b,g.u,f,j};
                    r.stage=5;
                    r.fast=min(r.fast,f+j);
                });
                if(match.t)return;
            }
        }
        if(next>=cap)break;
        cap=next;
    }
}
    Report visit(const Group &g){
        Report r;
        s.clear();for(auto &v:lands)v.clear();
        for(auto n:g.members)selectFloor(rowsIn[n].b,[&](Step a,I,int,int k,Step d){
            s.addCell(k,launch1585::cut(a,d));
        });
        int k=full.turn(g.a,g.b),maxn=0;
        for(int t=2;t<=30;t++){
            auto y=g.area.y.h+reach[t].h;
            int m=second(y,full);
            if(m&&g.u+bestGrade(y)+payoff(t+m,k)>=target)maxn=max(maxn,t+m);
        }
        if(!maxn)return r;
        vector<Speed> a;
        for(int i=0;i<=30;i++)a.push_back(motion(g,i,maxn,false,full,bestGrade(g.area.y.h+166)));
        for(int i=1;i<30&&!s.ids.empty();i++){
            p.clear();
            evolve(s,tmp,a[i].d,dy(0,i),-3050,[&](Step u,int id,int key){
                if(ts[id].y>=.9848077f)p.addCell(key,u);
            });
            if(p.ids.empty())continue;
            r.bounce++;
            float ceiling=-1e6f;
            for(int q:p.ids)ceiling=max(ceiling,p.p[q].y.h);
            int end=0,last=0;
            for(int t=i+1;t<=30;t++){
                float y=ceiling+shift(i,t-i).h;
                int m=second(y,full);
                if(m&&g.u+bestGrade(y)+payoff(t+m,k)>=target){end=t;last=max(last,t+m);}
            }
            for(int t=i+1;t<=end&&!p.ids.empty();t++){
                float y=g.area.y.h+reach[t].h;
                int m=second(y,full);
                bool ok=m&&g.u+bestGrade(y)+payoff(t+m,k)>=target;
                auto u=motion(g,t,last,false,full,bestGrade(g.area.y.h+166));
                evolve(p,tmp,u.d,dy(i,t-i),-2765,[&](Step u,int id,int key){
                    if(!ok)return;
                    int n=second(u.y.h,full);
                    if(!n||g.u+bestGrade(u.y.h)+payoff(t+n,k)<target)return;
                    add(lands[t],key,u);
                });
            }
        }
        if(r.bounce)r.stage=1;
        for(int t=2;t<=30;t++)if(!lands[t].empty()){
            r.stage=2;r.land+=lands[t].size();r.latest=t;r.earliest=min(t,r.earliest);
        }
        if(!refine){
            // Broad pass pools all immediate launches from a starting group.
            // Use a nonzero marker for the first overlap, with no timing claim.
            Release d;
            for(int t=2;t<=30;t++)if(!lands[t].empty())
                groundStep(g,t,lands[t],d,-65536,65535);
            secondLeg(d,r,1,false);
            return r;
        }
        // Refine by landing time and the facing BEFORE the second slide.
        // Overlap with the recorded landing is a subset of the wide test.
        for(int t=2;t<=30;t++)if(!lands[t].empty()){
            int left=g.a-512-t*513,right=g.b+512+t*513;
            int part=4096;
            for(int l=(left&~4095);l<=right;l+=part){
                Release d;
                groundStep(g,t,lands[t],d,l,l+part-1);
                if(!r.broad.t)secondLeg(d,r,t,false);
                if(r.broad.t&&!r.measured.t)secondLeg(d,r,t,true);
                if(r.measured.t)return r;
            }
        }
        return r;
    }
};
void run(FILE* out,const char* prior){
    int sz=stride*stride;
    for(int i=0;i<sz;i++)if(!cache[i].ready)initBlock(i);
    for(int n=0;n<=60;n++)for(int k=0;k<=513*n;k++)inc(n,k);
    vector<Group> queue;
    for(auto &[tag,g]:batches)queue.push_back(g);
    int n=queue.size();
    if(!prior)for(int i=0;i<n;i++){
        auto &g=queue[i];auto &p=g.area;
        printf("box,%d,%d,%d,%d,%d,%lld,%zu,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",
               i,g.face,g.a,g.b,g.u,g.count,g.members.size(),p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
    }
    vector<int> job;
    if(prior){
        set<int> seen;
        ifstream file(prior);assert(file);
        string row;
        while(getline(file,row)){
            replace(row.begin(),row.end(),',',' ');
            istringstream input(row);string m;int id,f,a,b,u,num,stage;
            input>>m>>id>>f>>a>>b>>u>>num>>stage;
            assert(input&&id>=0&&id<n&&m=="wide"&&stage>=0&&stage<=5);
            assert(!seen.count(id));seen.insert(id);
            auto &g=queue[id];
            assert(f==g.face&&a==g.a&&b==g.b&&u==g.u&&num==g.count);
            if(stage==5)job.push_back(id);
        }
        assert(int(seen.size())==n);
        sort(job.begin(),job.end());
    }else for(int i=0;i<n;i++)job.push_back(i);
    printf("Starting %zu groups\n",job.size());fflush(stdout);
    #pragma omp parallel num_threads(2)
    {
        Engine e;e.refine=prior!=nullptr;
        #pragma omp for schedule(dynamic)
        for(int j=0;j<int(job.size());j++){
            int i=job[j];auto &g=queue[i];
            optionalLists=0;auto r=e.visit(g);
            #pragma omp critical
            {
                if(prior)for(auto a:{r.broad,r.measured})fprintf(out,"%d,%d,%d,%d,%d,%d,",a.t,a.lo,a.hi,a.u,a.f,a.n);
                fprintf(out,"wide,%d,%d,%d,%d,%d,%lld,%d,%d,%d,%d,%d,%d,%d,%lld\n",i,g.face,g.a,g.b,g.u,g.count,
                    r.stage,r.bounce,r.land,r.earliest,r.latest,r.drop,r.fast,optionalLists);
                fflush(out);
            }
        }
    }
    assert(wide==0);
}
}
#ifndef RAIL_REGIONS_LIBRARY
int main(int argc,char **argv){
    if(argc!=3&&argc!=4)return 1;
    link1033::affineContacts=true;
    edge1033::prepare();
    sweep::setupBands();sweep::envelopes();
    sweep::load(argv[1]);
    FILE* out=fopen(argv[2],"wx");assert(out);
    sweep::run(out,argc==4?argv[3]:nullptr);
    if(ferror(out)||fclose(out))return 1;
}
#endif
