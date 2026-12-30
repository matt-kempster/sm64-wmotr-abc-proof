#pragma once
// Include after fresh14.cpp. Use on a grounded landing from an
// airborne butt slide, with velocity aligned to the landing facing.
// Natural interval extension of slide303. The incoming facing and
// velocity are aligned by the final air movement. The relative angle
// indexes the full table, independently of stored slide yaw.
I product(I a,I b){return hull(a*b.l,a*b.h);}
I ratioBound(I a,I b){
    assert(b.l>0);
    return hull({a.l/b.l,a.h/b.l},{a.l/b.h,a.h/b.h});
}
I length2(I x,I z){
    auto sq=[](I x){
        float l=x.l*x.l,h=x.h*x.h;
        return I((x.l<=0&&x.h>=0)?0.f:min(l,h),max(l,h));
    };
    auto s=sq(x)+sq(z);
    return {sqrtf(s.l),sqrtf(s.h)};
}

struct Vel{
    I x,z;
};
Vel bounds(M m,I mag,int lo,int hi){
    auto [x,y,z,v,b,f]=m;
    assert(f<1782&&v>=288);
    auto &t=ts[f];
    float vx=v*sn(b),vz=v*cs(b),old=sqrtf(vx*vx+vz*vz);
    float accel=10.f*sqrtf(t.x*t.x+t.z*t.z);
    I F(1e6,-1e6),D=F;
    for(int d=lo;d<hi;d+=16){
        float forward=cs(d);
        if(forward<0)forward*=.5f+.5f*v/100.f;
        F=hull(F,forward);D=hull(D,sn(d));
    }
    I loss=product(mag,F)*.02f+.98f;
    I u=I(vx)+product(mag*vz,D)*.05f,w=I(vz)-product(product(u,mag),D)*.05f;
    auto n=length2(u,w);
    u=product(ratioBound(u*old,n)+accel*sn(t.ang),loss);
    w=product(ratioBound(w*old,n)+accel*cs(t.ang),loss);
    return {u,w};
}
