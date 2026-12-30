// Invert all forty control updates with the measured release speed
// and facing but independently variable air input on every movement.
#define AIMLAUNCH_LIBRARY
#include "aimlaunch.cpp"
namespace reference1585 {
constexpr double speed=291.579803466796875;
constexpr int facing=-23408;
struct Range{I x=late::empty,z=late::empty;};
Range components[41];
void directions(){
    aimturn::build(40);
    for(int j=1;j<=40;j++)for(int a=-32768;a<32768;a++){
        auto v=aimturn::both(40,j,speed,facing,a);
        if(v.lo>v.hi)continue;
        I s(v.lo,v.hi);auto& d=components[j];
        d.x=hull(d.x,s*sn(a));d.z=hull(d.z,s*cs(a));
    }
}
constexpr float X=-6819.f,Y=-4155.064453125f,Z=-497.40478515625f;
void undo(Step& p,int j){
    auto d=components[j];
    alt::back(p,30,50);alt::back(p,150,50);
    p.x=p.x-d.x*.25f+I(-.002f,.002f);p.z=p.z-d.z*.25f+I(-.002f,.002f);
    p.y=p.y+min(18.75f,float(j-1))+I(-.002f,.002f);
}
void body(Step& p){alt::back(p,30,24);alt::back(p,60,50);}
// Assume the slope component of the last ground quarter scales the
// supplied vector by this floor's normal Y. The other pass grants
// arbitrary ground azimuth, including an impossible sideways slide.
bool canDrop(Step b,Step air,float ny,bool aligned){
    using namespace launch1585;
    float h=b.y.l;
    auto check=[&](I dx,I dz){
        Step e{b.x+dx,h,b.z+dz};
        refinedWall(e,30,24);refinedWall(e,60,50);
        e=cut(e,air);
        if(!valid(e))return false;
        for(int x=int(e.x.l);x<=int(e.x.h);x++)
        for(int z=int(e.z.l);z<=int(e.z.h);z++){
            float y;
            if(floorAt(x,h,z,y)&&h>y+100.f)return true;
        }
        return false;
    };
    if(aligned){
        I eps(-.002f,.002f);
        return check(eps+(-227.919678f*.25f*ny),eps+(-181.855438f*.25f*ny));
    }
    // Cover the full circle by 128 overlapping tangent boxes. The
    // half-arc is < 1.80 units for this radius, including rounding.
    for(int i=0;i<128;i++){
        float r=ny*float(reference1585::speed)*.25f;
        I eps(-1.81f,1.81f);
        if(check(eps+r*sn(i*512),eps+r*cs(i*512)))return true;
    }
    return false;
}
ofstream strips;
void solve(int q){
    Step p{X,{launch1585::minY,Y},Z};
    for(int j=40;j>=1;j--){
        for(int k=0;k<(j==40?q:4);k++){
            undo(p,j);
            if(k==0&&j==40){
                Step a=p;if(q==1)body(a);
                float low=1e6;
                for(int x=int(a.x.l);x<=int(a.x.h);x++)
                    for(int z=int(a.z.l);z<=int(a.z.h);z++){
                        float h,g;
                        int id=floorAt(x,a.y.l,z,h);
                        assert(id&&floorAt(x,a.y.h,z,g)==id&&g==h);
                        low=min(low,h);
                    }
                p.y.l=max(p.y.l,low);
            }
        }
        if(j>30&&!alt::nearby(p))return;
        body(p);
    }
    p.y=lift::clip(p.y,launch1585::window(40,q));
    fprintf(stderr,"q%d release X %.4f..%.4f Y %.4f..%.4f Z %.4f..%.4f\n",q,p.x.l,p.x.h,p.y.l,p.y.h,p.z.l,p.z.h);
    if(q==2){
        assert(p.x.l<=1423.1785888671875f&&1423.1785888671875f<=p.x.h);
        assert(p.y.l<=-1942.6053466796875f&&-1942.6053466796875f<=p.y.h);
        assert(p.z.l<=-2760&&-2760<=p.z.h);
    }
    Step a=p;
    alt::back(a,60,50);alt::back(a,30,24);
    // Before the final ground quarter, allow an arbitrary heading
    // and up to 74 effective units per axis including rounding.
    a.x=a.x+I(-74,74);a.z=a.z+I(-74,74);
    bool live=false;
    for(auto&t:ts)if(t.id&&t.y>.01&&t.low<=a.y.h&&t.high>=a.y.l){
        auto x0=std::max(int(a.x.l),min({t.v[0].x,t.v[1].x,t.v[2].x}));
        auto x1=std::min(int(a.x.h),max({t.v[0].x,t.v[1].x,t.v[2].x}));
        auto z0=std::max(int(a.z.l),min({t.v[0].z,t.v[1].z,t.v[2].z}));
        auto z1=std::min(int(a.z.h),max({t.v[0].z,t.v[1].z,t.v[2].z}));
        Step r=late::none;
        int cells=0,fixed=0;
        map<pair<int,int>,vector<int>> runs;
        for(int x=x0;x<=x1;x++)for(int z=z0;z<=z1;z++){
            if(!t.contains(x,z))continue;
            float y=t.floor(x,z);
            if(y<a.y.l||y>a.y.h)continue;
            Step b{launch1585::span(x),y,launch1585::span(z)};
            auto g=launch1585::edge({t.id,b},b.y,291.58f);
            if(!launch1585::valid(launch1585::cut(g,p)))continue;
            bool aligned=canDrop(b,p,t.y,true);
            if(!aligned&&!canDrop(b,p,t.y,false))continue;
            ++cells;fixed+=aligned;
            runs[{z,int(aligned)}].push_back(x);
            late::unite(r,{{float(x-(x<=0)),float(x+(x>=0))},y,{float(z-(z<=0)),float(z+(z>=0))}});
        }
        if(!cells)continue;
        if(q==2&&t.id==1541)live=true;
        for(auto &[key,xs]:runs)for(size_t i=0,j;i<xs.size();i=j){
            j=i+1;while(j<xs.size()&&xs[j]==xs[j-1]+1)j++;
            if(strips)strips<<q<<','<<t.id<<','<<key.first<<','<<xs[i]<<','<<xs[j-1]<<','<<key.second<<'\n';
        }
        printf("%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",q,t.id,cells,fixed,r.x.l,r.x.h,r.y.l,r.y.h,r.z.l,r.z.h);
    }
    if(q==2)assert(live);
}
}
int main(int argc,char **argv){
    using reference1585::strips;
    if(argc>1){strips.open(argv[1]);assert(strips);strips<<"quarter,last_support,z,x_min,x_max,reference_vector\n";}
    setup();alt::indexBlocks();launch1585::local();launch1585::build();
    reference1585::directions();
    puts("quarter,last_support,integer_queries,reference_vector,X_low,X_high,Y_low,Y_high,Z_low,Z_high");
    for(int q=1;q<=4;q++)reference1585::solve(q);
}
