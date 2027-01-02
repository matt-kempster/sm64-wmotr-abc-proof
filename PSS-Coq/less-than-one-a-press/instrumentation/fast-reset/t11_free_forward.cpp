// Independent forward enclosure from a seven-update freefall launch.
// Static geometry only. No controller or emulator state is loaded.
#ifndef TWIN1510_LIBRARY
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
#endif
namespace forward7 {
using namespace twin;
int W=4;
using Boxes=unordered_map<int,Step>;
Step whole{{-1e6,1e6},{-1e6,1e6},{-1e6,1e6}};
int bucket(float x){return int(floorf(x*(1.f/W)));}
// Split every output over four-unit grid boxes. Hull only within a box.
void add(Boxes &out,Step a) {
    crop(a);if(!valid(a))return;
    int l=bucket(a.x.l),r=bucket(a.x.h),m=bucket(a.z.l),n=bucket(a.z.h);
    for(int x=l;x<=r;x++)for(int z=m;z<=n;z++){
        Step b{clip(a.x,{float(x*W),float(x*W+W)}),a.y,clip(a.z,{float(z*W),float(z*W+W)})};
        auto i=out.emplace((x+8192)*32768+(z+8192),b);
        if(!i.second)unite(i.first->second,b);
    }
}
// If the ordered list would overflow, partition the whole input box.
// Every piece is retained, including its possible miss.
void forwardCell(Boxes &out,Step a,int up,int r,const vector<Tri*> &walls){
    bool clear=true;
    Side result[128];
    int count=hits({a.x,a.y+up,a.z},r,walls,whole,result,clear);
    if(count<0){
        Step b=a;
        I *p=&a.x,*q=&b.x;
        if(a.z.w()>p->w()){p=&a.z;q=&b.z;}
        if(a.y.w()>p->w()){p=&a.y;q=&b.y;}
        float m=(p->l+p->h)*.5f;
        assert(p->l<m&&m<p->h);p->h=m;q->l=m;
        forwardCell(out,a,up,r,walls);forwardCell(out,b,up,r,walls);
        return;
    }
    if(clear)add(out,a);
    for(int h=0;h<count;h++)add(out,{result[h].x,a.y,result[h].z});
}
// The regular calculator enumerates the ordered wall list for one probe.
// On this pass no target box and no yaw or ledge test can remove a push.
void forward(Boxes &v,int up,int r){
    Boxes out;
    for(auto &[j,p]:v) {
        for(int i=cell(int(p.x.l));i<=cell(int(p.x.h));i++)
        for(int k=cell(int(p.z.l));k<=cell(int(p.z.h));k++) {
            auto sect=[](I x,int i){float lo=(i<<bits)-8192;return clip(x,{lo-1,lo+(1<<bits)});};
            Step a{sect(p.x,i),p.y,sect(p.z,k)};
            if(!valid(a))continue;
            forwardCell(out,a,up,r,grid[i+dim*k].w);
        }
    }
    v.swap(out);
}

// Launch survey 0 encloses all 25,941 candidates from t11_fall.
// Survey 1 drops their individual position and height restrictions.
// Survey 2 checks the earlier separating cut at every possible lower height.
void go(int survey){
    Boxes v;
    int n=0;
    for(int f:{1507,1508}){
        for(auto a:ts[f].v)assert(1388<=a.x&&a.x<=2085&&-6267<=a.z&&a.z<=-5438);
        for(int x=1388;x<=2085;x++)for(int z=-6267;z<=-5438;z++){
            if(!ts[f].contains(x,z))continue;
            float h=ts[f].floor(x,z);
            if(h> -2264.75f)continue;
            if(survey==0&&(x<1680||x>1834||z< -6241||z> -5600||h< -2270.56f))continue;
            if(survey==1&&h< -2279.f)continue;
            add(v,{span(x),h,span(z)});
            n++;
        }
    }
    printf("survey %d support columns (including overlaps) %d\n",survey,n);
    if(survey==0)assert(n>=25941);
    // Either before both body probes, or after them. No check for ground
    // direction, ground clearance, actual takeoff or action availability.
    Boxes init=v;
    forward(v,60,50);forward(v,30,24);
    for(auto &[j,p]:init)add(v,p);
    for(auto &[j,p]:v){
        p.x=p.x+I(-73,73);
        p.z=p.z+I(-73,73);
    }
    forward(v,30,24);forward(v,60,50);
    for(int j=1;j<=7;j++){
        forward(v,60,50);forward(v,30,24);
        for(int k=0;k<4;k++){
            const int q=4*(j-1)+k+1;
            // JP and US displacement box from FreeRail.v. Independent
            // selection in every quarter grants additional freedom.
            for(auto &[key,p]:v){
                p.x=p.x+I(-71,-64);
                p.y=p.y+(1.f-j);
                p.z=p.z+I(13,20);
            }
            forward(v,150,50);forward(v,30,50);
            if(q<=11||q>=25){
                Step all=none;
                double best=1e12;
                for(auto &[key,p]:v){
                    unite(all,p);
                    // Larger XZ rectangle than the 66,177-point target.
                    double dx=max({0.,680.325-p.x.h,p.x.l-680.357});
                    double dz=max({0.,-5775.458-p.z.h,p.z.l+5775.394});
                    best=min(best,dx*dx+dz*dz);
                }
                assert(!v.empty());
                printf(" q%02d boxes %zu  max X %.6f",q,v.size(),all.x.h);
                if(q==11)assert(all.x.h<1882.95);
                if(q>=25){
                    printf("  distance %.6f",sqrt(best));
                    double cut=survey==0?43.12:25.26;
                    assert(best>cut*cut);
                }
                puts("");
            }
            if(q==11&&survey==2)return;
        }
    }
}
}
#ifndef T11_FORWARD_LIBRARY
int main(){setup();for(int survey:{0,1,2})forward7::go(survey);}
#endif
