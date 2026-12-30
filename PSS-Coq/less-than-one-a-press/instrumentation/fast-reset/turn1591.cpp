// Aligned post-air slide. Enclose the ground motion for both 1591 and
// 1592, including the extra yaw permitted by varying the 1597 contact.
// Use a fine lateral/speed subdivision where the inner edge is close.
// Precondition: the landed speed is positive in [298,322] and yaw is
// in [24646,29234]. The estimate is independent of camera/slide yaw.
#define PSS_EDGE1591_LIBRARY
#include "edge1591.cpp"
using namespace edge;
void velocity(int f){
    auto &t=ts[f];
    float a=10.f*sqrtf(t.x*t.x+t.z*t.z);
    Region v;Span d,sum;
    for(int y=24646&~15;y<=29234;y+=16){
        int n=y>=29152?128:y>=28800?32:8;
        for(int i=0;i<24*n;i++){
            Span s(298.f+i/float(n),298.f+(i+1)/float(n));
            Span loss(.98f-(.5f+.5f*s.h/100.f)*.02f,1.f);
            Region r{s*sn(y),s*cs(y)};
            Span old=length(r);
            for(int j=-n;j<n;j++){
                Span k(j/float(n),(j+1)/float(n));
                Region w=r;
                w.x=w.x+times(w.z,k)*.05f;
                w.z=w.z-times(w.x,k)*.05f;
                auto now=length(w);
                Span x0=divby(times(w.x,old),now)+a*sn(t.ang);
                Span z0=divby(times(w.z,old),now)+a*cs(t.ang);
                w.x=times(x0,loss);
                w.z=times(z0,loss);
                // Exclude slow results before using the dependence between
                // vx and vz. No need for their angle to be physically attainable.
                if(length(w).h<300)continue;
                v.add(w);
                sum.add(w.x-w.z);
                // Apply the positive common loss once, after projecting.
                // The rounded components have <=0.000031 error per product
                // and the expression below uses binary64 for the projection.
                double proj=690.*x0.l+189.*z0.l;
                d.add(float(proj*(proj<0?1.:loss.l)-.15));
            }
        }
    }
    printf("%d vx [%.6f,%.6f] vz [%.6f,%.6f] projection >= %.6f vx-vz <= %.6f\n",
      f,v.x.l,v.x.h,v.z.l,v.z.h,d.l,sum.h);fflush(stdout);
    assert(.989f<t.y&&t.y<.992f);
    assert(v.x.l>79 && v.x.h<239 && v.z.l> -308 && v.z.h< -187);
    assert(d.l>4100 && sum.h<465);
    assert(.989*79/4-.002>19 && .992*239/4+.002<60);
    assert(.992*308/4+.002<77 && .989*187/4-.002>46);
    assert(.989*4100/4-879*1.002>120 && .992*465/4+.004+2<118);
}
void coverage(){
    // All cells of the larger bands. Include the body check before the
    // first slide. At the subsequent queries allow 20 extra vertical
    // units around the destination, covering the rise from the old Y.
    for(int q=0;q<=4;q++){
        int cells=0;
        for(int x=5191+19*q;x<=5317+60*q;x++)
        for(int z=5025-77*q;z<=5228-46*q;z++){
            if(D(x,z)<120*q)continue;
            if(q==0&&!ts[1591].contains(x,z)&&!ts[1592].contains(x,z))continue;
            Tri* first=nullptr;
            for(auto t:grid[::box(x,z)].f)if(t->contains(x,z)){first=t;break;}
            assert(first && (first->id==1591||first->id==1592));
            float h=first->floor(x,z),selected;
            assert(clear(x,z,h));
            assert(floorAt(x,h-15,z,selected)==first->id);
            assert(h+160<ceiling(x,z,h));
            for(int f:{1591,1592})if(ts[f].contains(x,z))
                assert(fabsf(ts[f].floor(x,z)-h)<.01f);
            cells++;
        }
        printf("quarter %d, %d cells\n",q,cells);
        if(!q)assert(cells==20602);
    }
}
int main(){
    init();
    indexCeilings();
    for(int f:{1591,1592})velocity(f);
    coverage();
}
