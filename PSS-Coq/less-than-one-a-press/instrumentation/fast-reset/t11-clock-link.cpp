// Last-contact inversion including both pre-movement probes, no travel budget.
// See docs/t11-clock-link.md for hypotheses and interpretation.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
using namespace pillar;
namespace before {
using namespace flight;
constexpr float y0=-2348.819091796875f;
constexpr float x0=680.3411865234375f,z0=-5775.42578125f;
constexpr float low=268.1954345703125f,high=268.25f;
const int face=-13863;
struct Point{B x,z;};
bool overlap(B p,B q){return p.l<=q.h&&q.l<=p.h;}
int nodes;
set<int> seen;
Point band(int k){
    B dx=B(low,high)*sn(face)*.25f,dz=B(low,high)*cs(face)*.25f;
    B x={x0-1/64.f,x0+1/64.f},z={z0-1/32.f,z0+1/32.f};
    for(int i=0;i<k;i++){x=x-dx+B(-.00007f,.00007f);z=z-dz+B(-.0005f,.0005f);}
    return {x,z};
}
bool candidate(Region p,Point t,int r,vector<Tri*>& surfaces){
    // Every contact in a single query uses the original point.
    vector<Point> pts{{p.x,p.z}};
    bool allmiss=true;
    for(auto a:surfaces){
        auto f=contact(p,a,r);if(f==never)continue;
        seen.insert(a->id);
        auto d=p.x*a->x+p.y*a->y+p.z*a->z+a->o;
        B u=B(r)-B(max(d.l,-float(r)),min(d.h,float(r)));
        unsigned n=pts.size();
        if(f==always)allmiss=false;
        for(int j=0;j<n;j++){
            Point next={pts[j].x+u*a->x,pts[j].z+u*a->z};
            if(f==always)pts[j]=next;else pts.push_back(next);
        }
    }
    for(int j=allmiss;j<int(pts.size());j++)
        if(overlap(pts[j].x,t.x)&&overlap(pts[j].z,t.z))return true;
    return false;
}
void split(Region p,Point t,int r){
    nodes++;
    bool yes=false;
    lists(p,[&](auto& v){if(candidate(p,t,r,v))yes=true;});
    if(!yes)return;
    B* a=&p.x;for(B* b:{&p.y,&p.z})if(b->h-b->l>a->h-a->l)a=b;
    // An undecidable singleton is a failed check, never an exclusion.
    assert(a->l<a->h);
    float h=a->h,m=min(nextafterf(h,-INFINITY),.5f*(h+a->l));
    a->h=m;split(p,t,r);a->h=h;a->l=nextafterf(m,INFINITY);split(p,t,r);
}
void run(){
    printf("sin %.15f cos %.15f\n",sn(face),cs(face));
    for(int i=0;i<=4;i++){
        auto t=band(i);float h=0;
        int f=floorAt(t.x.l,y0,t.z.l,h);
        printf("q%d x[%.9f,%.9f] z[%.9f,%.9f] floor %d %.9f\n",i,t.x.l,t.x.h,t.z.l,t.z.h,f,h);
        assert(int(t.x.l)==int(t.x.h)&&int(t.z.l)==int(t.z.h));
        assert(f==(i?1504:1033));
        for(int k=int(-2427-i*9.38f);k<=int(y0+i*18.76f);k++){
            if(!i&&k==-2427)continue;
            float u;assert(floorAt(t.x.l,k,t.z.l,u)==f&&h==u);
            assert(max(h,float(k+1))+160.f<ceiling(t.x.l,t.z.l,h));
        }
        if(i){
            assert(y0<=h+100.f);
            // At most 37.5 upward speed after a bounce. Compare with
            // the last two mandatory lower-probe clearances.
            if(i==1)assert(h+9.38f<=-2381.f);
            else assert(h+(i-1)*9.38f<=-2363.25f);
            printf(" Y gap %.9f\n",y0-h);
        }else{
            float u;
            assert(h==y0&&floorAt(t.x.l,-2427,t.z.l,u)!=1033&&ts[1033].y<.9848077f);
            printf(" rail normal Y %.9f\n",ts[1033].y);
        }
        if(i<=1){
          Region required{t.x,i?B(-2362,-2333.25f):B(-2397,-2351),t.z};
          printf("contact q%d vote %d\n",i,contact(required,&ts[1034],50));
          assert(contact(required,&ts[1034],50)==always);
          lists(required,[&](auto& v){assert(find(v.begin(),v.end(),&ts[1034])!=v.end());});
        }
        for(auto [offset,r]:vector<pair<int,int>>{{150,50},{30,50},{60,50},{30,24}}){
            if(i==4&&(offset==150||(offset==30&&r==50)))continue;
            nodes=0;seen.clear();
            // q0 also tests the full elevated tolerance plus room to 100.
            B ys=B(i>1?-2363.25f-9.38f*(i-1):i?-2391.f:-2427.f,i?y0+i*18.76f:y0+101.f)+offset;
            for(int a=0;a<dim;a++)for(int b=0;b<dim;b++){
              if(grid[a+dim*b].w.empty())continue;
              float X=-8192+a*128,Z=-8192+b*128;
              Region loc{{max(nextafterf(-8192.f,INFINITY),X-1),min(nextafterf(8192.f,-INFINITY),X+128)},ys,{max(nextafterf(-8192.f,INFINITY),Z-1),min(nextafterf(8192.f,-INFINITY),Z+128)}};
              auto& lst=grid[a+dim*b].w;
              B u=loc.x,v=loc.z;
              for(auto w:lst){
                auto h=contact(loc,w,r);if(h==never)continue;
                u=u+B(0.f,2.f*r)*w->x;v=v+B(0.f,2.f*r)*w->z;
              }
              if(overlap(u,t.x)&&overlap(v,t.z))split(loc,t,r);
            }
            printf(" probe %d/%d nodes %d seen:",offset,r,nodes);
            for(int a:seen)printf(" %d",a);puts("");fflush(stdout);
        }
    }
}
}
int main(){init();indexCeilings();before::run();}
