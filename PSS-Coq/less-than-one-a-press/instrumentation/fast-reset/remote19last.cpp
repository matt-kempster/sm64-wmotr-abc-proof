#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Requires assertions and ordinary binary32."
#endif
#define PIN_TURN_GEOMETRY_LIBRARY
#include "pin_turn_geometry.cpp"
// Can any output of the last radius-50 pass end in this box?
// Require at least one wall on the target itself, as a sanity
// check on stationary cases in blocks without any wall.
bool possible(Step target,float up) {
    for(int k=0;k<dim*dim;k++){
        float x=((k%dim)<<bits)-8192,z=((k/dim)<<bits)-8192;
        Step p{{x-1,x+(1<<bits)},target.y+up,{z-1,z+(1<<bits)}};
        // image() drops the identity for a whole block when no
        // collision is possible. Check that branch explicitly.
        if(p.x.meets(target.x)&&p.z.meets(target.z)) {
            bool fixed=false;
            for(auto t:grid[k].w)if(t->id==866)fixed=true;
            assert(fixed);
        }
        if(witness(p,50,grid[k].w,target))return true;
    }
    return false;
}
int main(){
    setup();
    // The target itself must hit 866 throughout both height bands.
    for(float up:{30.f,60.f}){
        for(float x:{-3931.f,-3929.f})for(float z:{1671.f,1673.f})
        for(float y:{3034.f,3214.f}){
            Tri &t=ts[866];
            assert(t.x==1&&t.o==3930&&t.y==0&&t.z==0);
            assert(y+up>=t.low&&y+up<=t.high&&t.inside(x,y+up,z));
        }
        for(float r:{1.f,0.f}){
            Step goal{{-3930-r,-3930+r},up==30.f?I(3034,3114):I(3034,3214),{1672-r,1672+r}};
            bool open=possible(goal,up);
            printf("up %.0f radius %.0f possible %d\n",up,r,open);
            assert(!open);
        }
    }
}
