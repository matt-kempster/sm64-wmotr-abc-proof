// Last body-wall push into the height band in which an overhead road
// is eligible. Allow every initial X/Z, speed and action. A surviving
// interval need not have a support or an actual wall contact.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
namespace lowpoll {
// The generic inverse helper also keeps an unpushed point for an
// optional contact. Here at least one push has to be possible. Enclose
// outcomes with a designated hit and let every other hit be optional.
bool moved(Step a,float r,const vector<Tri*>& list,Step want){
    vector<pair<Tri*,I>> possible;
    for(auto t:list){
        if(a.y.l>t->high||a.y.h<t->low)continue;
        I d=a.x*t->x+a.y*t->y+a.z*t->z+t->o;
        if(d.l>r||d.h< -r)continue;
        I u=t->proj?a.z*(-1):a.x;
        bool skip=false;
        for(int j=0;j<3;j++){
            I side=(t->h[j]-a.y)*t->du[j]-(t->u[j]-u)*t->dh[j];
            if(!t->pos)side=side*(-1);
            if(side.l>0)skip=true;
        }
        if(!skip)possible.emplace_back(t,r-I(max(d.l,-r),min(d.h,r)));
    }
    for(auto &hit:possible){
        I x=a.x,z=a.z;
        for(auto [t,d]:possible){
            if(t!=hit.first)d.l=0;
            x=x+d*t->x;z=z+d*t->z;
        }
        if(x.meets(want.x)&&z.meets(want.z))return true;
    }
    return false;
}
bool possible(Step p, float r, const vector<Tri*>& list, Step want, int k=0){
    if(!moved(p,r,list,want)||!image(p,r,list,want))return false;
    if(k>=24)return true;
    Step b=p;
    if(p.x.w()>p.z.w())p.x.h=b.x.l=(p.x.l+p.x.h)*.5f;
    else p.z.h=b.z.l=(p.z.l+p.z.h)*.5f;
    return possible(p,r,list,want,k+1)||possible(b,r,list,want,k+1);
}
bool reaches(Step want,float up,float r){
    for(auto &b:blocks){
        float reach=1+101*b.walls->size();
        if(want.x.l>b.x.h+reach||want.x.h<b.x.l-reach||
           want.z.l>b.z.h+reach||want.z.h<b.z.l-reach)continue;
        if(possible({b.x,want.y+up,b.z},r,*b.walls,want))return true;
    }
    return false;
}
// A second pass on the surviving boxes. The prior end height must be
// an actual static height at some integer query. Grant all covering
// surfaces and priority orders. Keep the entire fraction of that cell.
bool forward(Step prev,Step target,int k=0){
    Step p=prev;
    refinedWall(p,60,50);refinedWall(p,30,24);
    if(!p.x.meets(target.x)||!p.z.meets(target.z))return false;
    if(k==14)return true;
    Step b=prev;
    if(prev.x.w()>prev.z.w())prev.x.h=b.x.l=(prev.x.l+prev.x.h)*.5f;
    else prev.z.h=b.z.l=(prev.z.l+prev.z.h)*.5f;
    return forward(prev,target,k+1)||forward(b,target,k+1);
}
bool snap(Step a,Step target){
    assert(a.x.l>0&&a.z.l>0&&a.x.h<8191&&a.z.h<8191);
    for(int x=int(a.x.l);x<=int(a.x.h);x++)
    for(int z=int(a.z.l);z<=int(a.z.h);z++)
    for(auto t:grid[box(x,z)].f)if(t->contains(x,z)){
        float h=t->floor(x,z);
        if(!target.y.meets(h))continue;
        Step cell{{float(x),nextafterf(x+1.f,-INFINITY)},h,{float(z),nextafterf(z+1.f,-INFINITY)}};
        if(forward(cell,target))return true;
    }
    return false;
}
void scan(int id){
    auto &t=ts[id];
    int xl=8192,xh=0,zl=8192,zh=0;
    for(auto p:t.v){
        xl=min(xl,p.x);xh=max(xh,p.x);zl=min(zl,p.z);zh=max(zh,p.z);
    }
    assert(xl>0&&zl>0&&t.y>.01f);
    int count=0,wall=0,moves=0,prior=0;
    Step region{{1e5,-1e5},{1e5,-1e5},{1e5,-1e5}};
    for(int i=xl;i<=xh;i+=16)for(int j=zl;j<=zh;j+=16){
        int n=0;I height(1e6,-1e6);
        for(int x=i;x<i+16;x++)for(int z=j;z<j+16;z++)if(t.contains(x,z)){
            height=hull(height,t.floor(x,z));n++;
        }
        if(!n)continue;
        count+=n;
        Step p{{float(i),float(i+16)},height+I(-79.03f,0),{float(j),float(j+16)}};
        if(!reaches(p,30,24)&&!reaches(p,60,50))continue;
        wall+=n;
        for(int x=i;x<i+16;x++)for(int z=j;z<j+16;z++)if(t.contains(x,z)){
            float h=t.floor(x,z);
            Step q{{float(x),nextafterf(x+1.f,-INFINITY)},I(h)+I(-79.03f,-.25f),
                   {float(z),nextafterf(z+1.f,-INFINITY)}};
            if(!reaches(q,30,24)&&!reaches(q,60,50))continue;
            moves++;
            Step a=q;pre(a,30,24);pre(a,60,50);
            if(!snap(a,q))continue;
            region.x=hull(region.x,q.x);region.y=hull(region.y,q.y);region.z=hull(region.z,q.z);
            prior++;
        }
    }
    #pragma omp critical
    {
        printf("%d cells %d tile %d moved %d support %d",id,count,wall,moves,prior);
        if(prior)region.show();
        puts("");fflush(stdout);
    }
}
}
int main(int argc,char**argv){
    setup();
    if(argc>1){
        for(int i=1;i<argc;i++)lowpoll::scan(atoi(argv[i]));
        return 0;
    }
    #pragma omp parallel for schedule(dynamic,1)
    for(int f=1591;f<=1612;f++)lowpoll::scan(f);
}
