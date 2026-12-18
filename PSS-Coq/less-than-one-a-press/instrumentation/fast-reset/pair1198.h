#pragma once
#include "../late-1042/search/motion.h"

// Detect consecutive upper pushes during one quarter step. A pair alone
// says nothing about leaving the ground, landing or collecting the star.
struct Pair {
    bool prev=false, pair=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int id,float,float,float) {
        if(q && r==50 && prev && (id==1034 || id==1038)) pair=true;
        prev=q && r==50 && id==903;
    }
};
