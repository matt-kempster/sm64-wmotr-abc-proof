#pragma once
// Upper bound on Z for post-rebound flight. Includes ordinary positive
// static pushes, freefall sideways speed and 513 yaw units per update.
// Requires motion.h and the wall/trig checks in back1585.cpp.
inline double back1585_cap(float z,float s,int a,int moves){
    assert(s>=135 && s<=400 && moves>=0 && moves<=27 && z<4060);
    double out=std::max(-1689.,double(z))+356.;
    for(int k=1;k<=moves;k++){
        double v=double(s)+.16*k;
        int d=std::max(0,std::abs(a)-513*k-15)&~15;
        // For d>=1024, the table envelope decreases. Near zero allow
        // the best direction in a circle slightly enlarged for lookup.
        double step=d>=1024 ? v*std::max(0.f,cs(d))+10.*std::abs(sn(d))
                           : std::sqrt((v*v+100)*1.000001);
        out+=step+.02;
    }
    return out;
}
