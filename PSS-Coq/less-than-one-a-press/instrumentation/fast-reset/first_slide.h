#pragma once
// Include after relaunch_mesh.cpp for the static motion and geometry types.
// Positive deceleration reconstructs the uncapped horizontal vector.
// Direction is relative to stored slide yaw and magnitude is normalized.
inline Motion slideVector303(const M& m,float vx,float vz,int d,float mag){
    float f=cs(d);
    float n=sqrtf(vx*vx+vz*vz);
    if(f<0)f*=.5f+.5f*m.s/100.f;
    float loss=(m.f>=1782?.96f:.98f)+mag*f*.02f;
    vx+=vz*mag*sn(d)*.05f;
    vz-=vx*mag*sn(d)*.05f;
    float b=sqrtf(vx*vx+vz*vz);
    const auto& t=ts[m.f];
    float a=(m.f>=1782?8.f:10.f)*sqrtf(t.x*t.x+t.z*t.z);
    vx=(vx*n/b+a*sn(t.ang))*loss;
    vz=(vz*n/b+a*cs(t.ang))*loss;
    int yaw=angle(vz,vx),diff=s16(yaw-m.a);
    assert(abs(diff)<16384);
    return {vx,vz,sqrtf(vx*vx+vz*vz),s16(m.a+clamp(diff,-512,512))};
}
inline Motion slide303(const M& m,int d,float mag){
    return slideVector303(m,m.s*sn(m.a),m.s*cs(m.a),d,mag);
}
