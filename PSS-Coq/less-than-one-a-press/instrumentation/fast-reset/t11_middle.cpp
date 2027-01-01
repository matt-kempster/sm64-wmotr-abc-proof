// Search on the landing cuboid from the earlier inverse fit.
// Speeds here are incoming, before the ground slide. No camera integration.
#define T11_RETURN_LIBRARY
#include "t11_return.cpp"
namespace middle {
using namespace flight;
M cell(float speed){
    // Derive X and Z from the original inverse fit, not from the later
    // flight. The entire patch and the forward constraints refer to it.
    Link l{};
    assert(link({198,-864,0,294.3f,6144,1817},l));
    return {l.land.x,l.land.y,l.land.z,speed,-13863,1033};
}
struct Fit{
    float speed;
    int first,bend,late,post;
    Turns dirs()const{
        Turns d=base;
        d[1]+=first;d[2]+=first;
        for(int i=19;i<=27;i++)d[i]+=bend;
        for(int i=28;i<=35;i++)d[i]+=late;
        return d;
    }
};
struct Best {
    float err=99999;
    Fit fit{};
    Run end{};
    void print(){
        auto p=fit;
        printf("speed %.8f early %d bend %d late %d post %d err %.3f b %d.%d ff %d bounce",
            p.speed,p.first,p.bend,p.late,p.post,err,end.b,end.quarter,end.ff);
        end.bounce.print();printf(" end");end.m.print();puts("");
    }
};
bool before(Run& a,const Turns& d){
    for(int i=1;i<=35;i++){
        if(!a.step(i,d[i])||a.ff)return false;
        if(a.b)return true;
    }
    return false;
}
bool after(Run& a,int n,Fit p){
    for(int j=1;j<=n;j++){
        int d=a.ff?32768:p.post;
        if(!a.step(j+a.b,d)||(j<n&&a.m.z>=5653))return false;
    }
    return a.ff;
}
Best search(float s){
    M m=cell(s),u;
    Motion v=slide303(m,groundDir,1);
    assert(exitAt(m,v,u));
    u.print();puts("");
    map<pair<int,int>,int> bounces,ready;
    int count=0,ends=0,success=0;
    Best best;
    for(int first=-4000;first<=1200;first+=64)
    for(int bend=0;bend<=10500;bend+=512)
    for(int late=-4000;late<=6000;late+=512){
        Fit p{s,first,bend,late,0};
        Run r{u};
        if(!before(r,p.dirs()))continue;
        ++bounces[{r.b,r.quarter}];
        if(r.bounce.f!=1585&&r.bounce.f!=1417)continue;
        for(int n=21;n<=26;n++){
            if(!low(r.m.y+39.5f*n-2*n*n))continue;
            ++ready[{r.b,r.quarter}];count++;
            for(p.post=22016;p.post<=32768;p.post+=256){
                Run a=r;
                if(!after(a,n,p))continue;
                ends++;
                float err=max(abs(a.m.x+6385),abs(a.m.z-5770));
                if(!hit(a))continue;
                success++;
                if(err<best.err)best={err,p,a};
            }
        }
    }
    for(auto [k,vv]:bounces)printf("b %d.%d %d ready %d\n",k.first,k.second,vv,ready[k]);
    printf("ready %d ends %d hits %d\n",count,ends,success);
    assert(success>0);best.print();fflush(stdout);
    return best;
}
constexpr Fit plans[]={
    {290.f,-1120,4608,-2464,26624},
    {291.f,-1120,3072,2144,28160},
    {291.9f,-2272,1024,-3488,23808}
};
struct Schedule {
    // Index 0 is the ground input. Record the selected stick angle in
    // camera coordinates in the projected check. The same table picks a
    // single raw stick pair per angle.
    Turns input{};
    int quarter=0,ff=0;
    M end{};
};
bool reaches(M q,Fit p,bool project,bool verbose=false,Schedule* trace=nullptr){
    int changed=0;
    int g=project?nearest(groundDir,stored,landingCamera,changed):groundDir;
    if(trace)trace->input[0]=project?s16(g+stored-landingCamera):g;
    Motion v=slide303(q,g,1);
    Run a{};
    if(!exitAt(q,v,a.m))return false;
    auto d=p.dirs();
    if(verbose){printf("exit");a.m.print();puts("");}
    for(int i=1;i<=58;i++){
        int bin=!a.b?d[i]:a.ff?32768:p.post;
        if(project)bin=nearest(bin,a.m.a,flight::ref[i-1].camera,changed);
        if(trace)trace->input[i]=project?s16(bin+a.m.a-flight::ref[i-1].camera):bin;
        if(!a.step(i,bin)||(i<58&&a.m.z>=5653))return false;
        if(verbose&&(i==a.b||i==a.ff||i==58)){
            printf("air %d q%d",i,a.quarter);a.m.print();
            printf(" vy %.6f changes %d\n",a.vy,changed);
        }
    }
    if(trace){trace->quarter=a.quarter;trace->ff=a.ff;trace->end=a.m;}
    return a.b==34&&a.bounce.f==1585&&hit(a);
}
void patch(Fit p,bool project){
    auto m=cell(p.speed);
    int good=0;
    for(int i=-256;i<=256;i++)
    for(int j=-64;j<=64;j++){
        M q=m;
        q.x+=i/16384.f;q.z+=j/2048.f;
        assert(ts[1033].floor(q.x,q.z)==m.y);
        good+=reaches(q,p,project,!i&&!j);
    }
    printf("patch %.7f projected %d hits %d/66177\n",p.speed,project,good);
    assert(good==66177);
}
}
#include "t11_patch.h"
namespace middle {
// Two choices from the +291 grid. Check each independently across
// the entire band instead of selecting a turn based on incoming speed.
constexpr Fit fixedChoices[]={{291.f,-2464,1536,-4000,23296},
                              {291.f,-1440,0,-2976,23552}};
void constant(bool project,Fit common){
    M m=cell(290);
    set<Turns> schedules;
    map<pair<int,int>,int> timings;
    Bounds x,y,z;
    for(int i=0;i<=65536;i++){
        m.s=290.f+i/32768.f;
        Schedule r;
        patch1033::Position box{0,0,0};
        assert(patch1033::bound(m,common,project,&box));
        assert(reaches(m,common,project,i==0||i==65536,&r));
        schedules.insert(r.input);
        timings[{r.quarter,r.ff}]++;
        assert(box.x.l<=r.end.x&&r.end.x<=box.x.h);
        assert(box.y.l<=r.end.y&&r.end.y<=box.y.h);
        assert(box.z.l<=r.end.z&&r.end.z<=box.z.h);
        x.take(box.x.l);x.take(box.x.h);y.take(box.y.l);y.take(box.y.h);
        z.take(box.z.l);z.take(box.z.h);
    }
    printf("common first %d projected %d schedules %zu whole X",common.first,project,schedules.size());
    x.show();printf(" Y");y.show();printf(" Z");z.show();puts("");
    for(auto [key,n]:timings)printf("quarter %d freefall %d count %d\n",key.first,key.second,n);
    assert(schedules.size()==1&&timings.size()==1);
}
vector<int> cover(bool project,bool whole){
    M m=cell(290);
    int count=0,miss=0,used[size(plans)]={};
    vector<int> index;
    Bounds missing;
    for(int i=0;i<=65536;i++){
        m.s=290.f+i/32768.f;
        count++;
        bool ok=false;
        for(int k=0;k<int(size(plans));k++){
            if(whole?!patch1033::bound(m,plans[k],project):!reaches(m,plans[k],project))continue;
            if(whole)assert(reaches(m,plans[k],project));
            used[k]++;index.push_back(k);ok=true;break;
        }
        if(!ok){miss++;missing.take(m.s);}
    }
    printf("speeds %d projected %d whole %d misses %d ",count,project,whole,miss);
    if(miss)missing.show();
    for(auto c:used)printf(" %d",c);
    puts("");fflush(stdout);
    assert(miss==0&&index.size()==65537);
    if(whole){
        for(int i=0,j;i<int(index.size());i=j){
            j=i+1;
            while(j<int(index.size())&&index[j]==index[i])++j;
            printf("plan %d inclusive offsets %d %d\n",index[i]+1,i,j-1);
        }
    }
    return index;
}
}
#ifndef T11_MIDDLE_LIBRARY
int main(int argc,char**argv){
    assert(argc>=2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();flight::sticks();
    if(argc>2)for(auto p:middle::plans)middle::search(p.speed);
    vector<int> ideal;
    for(bool proj:{false,true}){
        for(auto p:middle::plans)middle::patch(p,proj);
        middle::cover(proj,false);
        auto actual=middle::cover(proj,true);
        if(!proj)ideal=actual;
        else printf("same plans %d\n",int(ideal==actual));
        for(auto p:middle::fixedChoices)middle::constant(proj,p);
    }
}
#endif
