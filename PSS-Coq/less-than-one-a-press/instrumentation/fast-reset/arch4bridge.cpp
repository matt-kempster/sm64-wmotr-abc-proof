// Final grounded update after intersecting earlier landing and takeoff
// boxes. Test the entire horizontal map and the full allowed height span.
// In each query either z<=563, or no positive Z correction is possible.
#define PSS_ARCH4_LIBRARY
#include "arch4.cpp"
int main(){
    setup();
    float edge=nextafterf(8192,0);
    puts("offset,radius,upper_input_z,upper_output_z,positive_above_563");
    for(auto [up,r] : {pair{30,24},pair{60,50}}){
        // Above 563, even a tiny positive correction could matter.
        // Exclude any wall with a positive Z normal that could apply in
        // that slab. The other normals cannot increase an input float.
        int positive=0;
        for(int ix=0;ix<dim;++ix)
        for(int iz=cell(563);iz<=cell(819);++iz){
            I x((ix<<bits)-8193,((ix+1)<<bits)-8192);
            I z(max(563,(iz<<bits)-8193),min(819,((iz+1)<<bits)-8192));
            I y=I(-1764,-1124)+float(up);
            for(auto t:grid[ix+dim*iz].w){
                if(t->z<=0||y.l>t->high||y.h<t->low)continue;
                I d=x*t->x+y*t->y+z*t->z+t->o;
                if(d.l<=r&&d.h>=-r)positive++;
            }
        }
        for(int k=0;k<=4;++k){
            float bound=563+64*k;
            float high=-edge;
            for(int y=-1764;y< -1124;y+=16)
            for(int z=-8192;z<bound;z+=8){
                Step p{{-edge,edge},{float(y),float(y+16)},
                       {max(-edge,float(z)),min(bound,float(z+8))}};
                pushBox(p,up,r);
                high=max(high,p.z.h);
                if(z>=563&&p.z.h>min(bound,float(z+8)))return 2;
            }
            printf("%d,%d,%g,%.9g,%d\n",up,r,bound,high,positive);
        }
    }
}
