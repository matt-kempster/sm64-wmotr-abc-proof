// Final grounded update after intersecting earlier landing and takeoff
// boxes. Test the entire horizontal map and the full allowed height span.
// In each query either z<=563, or no positive Z correction is possible.
#define PSS_ARCH4_LIBRARY
#include "arch4.cpp"
// "extra" permits a first controlled movement of four quarters of
// 100 each. The aimed slide then has at most four quarters of 39.
int main(int argc,char**argv){
    const bool extra=argc==2&&string(argv[1])=="extra";
    const int base=extra?285:563, end=extra?1119:819;
    const int bottom=extra?-2200:-1764, top=extra?-800:-1124;
    setup();
    float edge=nextafterf(8192,0);
    if(extra)puts("offset,radius,upper_input_z,upper_output_z,positive_above_285,initial_high");
    else puts("offset,radius,upper_input_z,upper_output_z,positive_above_563");
    for(auto [up,r] : {pair{30,24},pair{60,50}}){
        // Above base, even a tiny positive correction could matter.
        // Exclude any wall with a positive Z normal that could apply in
        // that slab. The other normals cannot increase an input float.
        int positive=0;
        for(int ix=0;ix<dim;++ix)
        for(int iz=cell(base);iz<=cell(end);++iz){
            I x((ix<<bits)-8193,((ix+1)<<bits)-8192);
            I z(max(base,(iz<<bits)-8193),min(end,((iz+1)<<bits)-8192));
            I y=I(bottom,top)+float(up);
            for(auto t:grid[ix+dim*iz].w){
                if(t->z<=0||y.l>t->high||y.h<t->low)continue;
                I d=x*t->x+y*t->y+z*t->z+t->o;
                if(d.l<=r&&d.h>=-r)positive++;
            }
        }
        for(int k=0;k<=(extra?0:4);++k){
            float bound=base+64*k;
            float high=-edge,initial=-edge;
            for(int y=bottom;y<top;y+=16)
            for(int z=-8192;z<bound;z+=8){
                Step p{{-edge,edge},{float(y),float(y+16)},
                       {max(-edge,float(z)),min(bound,float(z+8))}};
                Step before=p;
                pushBox(p,up,r);
                if(extra && p.z.h>base){
                    p.z.h=-edge;
                    for(int x=-8192;x<8192;x+=128){
                        Step s=before;
                        s.x=I(max(-edge,float(x)),min(edge,float(x+128)));
                        pushBox(s,up,r);
                        if(s.z.h<=base){p.z.h=max(p.z.h,s.z.h);continue;}
                        for(int a=x;a<x+128;a+=2)
                        for(int b=y;b<y+16;b+=2){
                            Step u=before;
                            u.x=I(max(-edge,float(a)),min(edge,float(a+2)));
                            u.y=I(b,b+2);
                            pushBox(u,up,r);
                            p.z.h=max(p.z.h,u.z.h);
                        }
                    }
                }
                high=max(high,p.z.h);
                if(y<=-1365 && y+16>=-1483)initial=max(initial,p.z.h);
                if(z>=base&&p.z.h>min(bound,float(z+8)))return 2;
            }
            printf("%d,%d,%g,%.9g,%d",up,r,bound,high,positive);
            if(extra)printf(",%.9g",initial);
            puts("");
        }
    }
}
