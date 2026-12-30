#pragma once
#include "../late-1042/search/motion.h"

struct Hit {
    int dyaw;
    float vx, vz, x, z, gap, height;
    int climb;
};

// The observed speeds keep the air update inside both drag thresholds.
// Enumerate the full-magnitude intended directions, one per trig bin.
// The game looks up the sine and cosine after dropping four low bits.
inline bool quarter(M m, int da, float vy, Hit &out, int face=783, int rail=981, int road=0) {
    assert(m.s > 0.35f && m.s < 4.f);
    float speed = (m.s - .35f) + cs(da)*1.5f;
    float side = sn(da)*10.f;
    float vx = speed*sn(m.a) + side*sn(m.a+0x4000);
    float vz = speed*cs(m.a) + side*cs(m.a+0x4000);
    float ix = m.x+vx/4, iz = m.z+vz/4, y = m.y+vy/4;
    float x=ix,z=iz,r,h;
    int upper=wall(x,y+150,z,50,1), lower=wall(x,y+30,z,50,1);
    if (upper || lower!=face || (x-ix)*vx+(z-iz)*vz>0) return false;
    if (floorAt(x,y,z,r)!=(road ? road : m.f) || y<=r) return false;
    float a=x-ts[face].x*60.f,b=z-ts[face].z*60.f;
    if (floorAt(a,y+160,b,h)!=rail || h-y<=100) return false;
    // If a climb finishes at the grab position, its final translation
    // is 14 units inward. Only check the floor under that endpoint.
    int yaw=ts[face].ang+0x8000;
    float atEnd;
    int climb=floorAt(a+14.f*sn(yaw),h,b+14.f*cs(yaw),atEnd);
    out={int(s16(da)),vx,vz,x,z,y-r,h,climb};
    return true;
}
