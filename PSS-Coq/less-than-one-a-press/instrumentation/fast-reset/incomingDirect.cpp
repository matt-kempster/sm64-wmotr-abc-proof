// Reverse the six supplied 1597 direct transfers through the prior rebound.
#define PSS_INCOMING1597_LIBRARY
#include "incoming1597.cpp"
#include "first_slide.h"
struct Direct {
    M start,edge,bounce;
    int q;
    array<bool,35> ok{};
};
bool same(M a,M b){
    return a.x==b.x&&a.z==b.z&&a.y==b.y&&a.s==b.s&&a.a==b.a&&a.f==b.f;
}
M parse(istringstream& row){
    M m{};
    row>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
    assert(row);return m;
}
// Replay the update after the first rebound, full forward. Require
// all intervening quarters to stay airborne and no wall push.
bool grounds(Direct d,int age){
    auto [x,y,z,s,a,f]=d.bounce;
    float h;
    if(wall(x,y+60,z,50,0)||wall(x,y+30,z,24,0))return false;
    if(!floorAt(x,y,z,h)||(age+1>30&&y-h>500))return false;
    s-=.35f;s+=1.5f;s-=1.f;
    float vy=min(37.5f,age*2.f);
    for(int k=1;k<=d.q;k++){
        x+=.25f*(s*sn(a));z+=.25f*(s*cs(a));y+=.25f*vy;
        if(wall(x,y+150,z,50,k)||wall(x,y+30,z,50,k))return false;
        f=floorAt(x,y,z,h);
        if(!f||max(h,y)+160.f>=ceiling(x,z,h))return false;
        if(y<=h)return k==d.q&&same({x,h,z,s,a,f},d.start);
    }
    return false;
}
vector<Direct> prepare(const char* file){
    ifstream in(file);assert(in);
    vector<Direct> trials;
    string line;int total=0;
    while(getline(in,line)){
        istringstream row(line);string tag;int mode,dir;
        row>>tag;if(tag!="unforced")continue;
        row>>mode>>dir;
        if(mode!=2)continue;
        M m=parse(row),edge=parse(row);total++;
        Entry p{};assert(startPoint(m.f,m.x,m.z,p));p.input=m;
        Contacts c{};Exit e{};
        assert(roll(p,slide303(m,0,1.f),c,e)&&same(e.end,edge));
        float x=m.x,z=m.z;
        for(int q=1;q<=4;q++){
            x-=.25f*(m.s*sn(m.a));z-=.25f*(m.s*cs(m.a));
            for(auto t:grid[box(x,z)].f){
                if(!t->contains(x,z)||t->y<.9848077f)continue;
                float y=t->floor(x,z),h;
                if(floorAt(x,y,z,h)!=t->id||y+160.f>=ceiling(x,z,h))continue;
                Direct d{m,edge,{x,y,z,m.s+1.f-1.5f+.35f,m.a,t->id},q};
                int n=0;
                for(int age=1;age<=34;age++)if(grounds(d,age))d.ok[age]=true,n++;
                if(!n)continue;
                printf("yaw%d q%d first",m.a,q);d.bounce.print();printf(" ages %d..%d\n",
                    int(find(d.ok.begin(),d.ok.end(),true)-d.ok.begin()),
                    34-int(find(d.ok.rbegin(),d.ok.rend(),true)-d.ok.rbegin()));
                trials.push_back(d);
            }
        }
    }
    assert(total==6);
    return trials;
}

static thread_local bool filterDrop=false;
static thread_local int candidateFloor=0;
static bool overlap(Step& a,Step b){
    auto both=[](I &x,I y){x={max(x.l,y.l),min(x.h,y.h)};return x.l<=x.h;};
    return both(a.x,b.x)&&both(a.y,b.y)&&both(a.z,b.z);
}
// Enclose both grounded wall passes, starting from the candidate
// quarter on a specific supported integer position.
void groundPush(Step& p,float offset,float radius){
    I x=p.x,z=p.z,y=p.y+offset;
    for(int i=cell(int(x.l));i<=cell(int(x.h));i++)
    for(int j=cell(int(z.l));j<=cell(int(z.h));j++){
        I xx=x,zz=z;
        for(auto t:grid[i+dim*j].w){
            if(y.l>t->high||y.h<t->low)continue;
            I d=x*t->x+y*t->y+z*t->z+t->o;
            if(d.l>radius||d.h< -radius)continue;
            I u=t->proj?z*(-1):x;
            bool skip=false;
            for(int k=0;k<3;k++){
                I side=(t->h[k]-y)*t->du[k]-(t->u[k]-u)*t->dh[k];
                if(!t->pos)side=side*(-1);
                if(side.l>0)skip=true;
            }
            if(skip)continue;
            I push(0,radius-max(-radius,d.l));
            xx=xx+push*t->x;zz=zz+push*t->z;
        }
        p.x=hull(p.x,xx);p.z=hull(p.z,zz);
    }
}
bool compatibleDrop(Step point,Step before,Step after,int f){
    if(!filterDrop)return true;
    if(!overlap(point,before))return false;
    groundPush(point,30,24);groundPush(point,60,50);
    if(!overlap(point,after)||!crop1597(point,100))return false;
    candidateFloor=f;
    return true;
}
// Coarse and then finer bins, both centered on the actual rebound yaw.
// Passing a bin only means that this test cannot exclude it.
bool aimed(M target,int age,int q,int lag){
    int low=target.a-512*age,high=target.a+512*age;
    for(int i=low;i<=high;i+=512){
        int last=min(high,i+511);
        if(!check1597(target,age,q,0,0,0,false,lag,i,last))continue;
        for(int j=i;j<=last;j+=128)
            if(check1597(target,age,q,0,0,0,false,lag,j,min(last,j+127)))return true;
    }
    return false;
}
struct Counts {int yaw,q,age,broad=0,aligned=0,local=0;};
int main(int argc,char**argv){
    assert(argc==2);setup();indexCeilings();
    auto ds=prepare(argv[1]);
    assert(ds.size()==8);
    vector<pair<Direct,int>> work;
    for(auto d:ds){
        for(int a=d.bounce.a-7*512-8192;a<=d.bounce.a+7*512+8192;a+=16)assert(cs(a)<0);
        for(int age=1;age<=34;age++)if(d.ok[age])work.push_back({d,age});
    }
    fflush(stdout);
    vector<Counts> out(work.size());
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(size_t k=0;k<work.size();k++){
        auto [d,age]=work[k];
        Counts c{d.start.a,d.q,age};
        for(int q=1;q<=4;q++){
            if(!check1597(d.bounce,age,q,0,0,0,false))continue;
            c.broad|=1<<(q-1);
            filterDrop=false;
            if(aimed(d.bounce,age,q,1024)){
                c.aligned|=1<<(q-1);
                filterDrop=true;
                if(aimed(d.bounce,age,q,1024)){
                    c.local|=1<<(q-1);
                    printf("local yaw%d age%d q%d floor%d\n",c.yaw,age,q,candidateFloor);
                }
            }
        }
        out[k]=c;
        if(c.broad)printf("direct yaw%d q%d age%d mask%d aligned%d local%d\n",c.yaw,c.q,age,c.broad,c.aligned,c.local);
        fflush(stdout);
    }
    int n=0,m=0,l=0;
    for(auto c:out){
        n+=__builtin_popcount(c.broad);
        m+=__builtin_popcount(c.aligned);
        l+=__builtin_popcount(c.local);
    }
    printf("total cases %zu support %d aligned %d local %d\n",4*work.size(),n,m,l);
}
