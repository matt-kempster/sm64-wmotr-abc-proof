#pragma once
#include "../late-1042/search/motion.h"

// Shared static freefall approximation. Check ceiling, ledge, actual analog
// strength and action transitions separately in a game replay.
struct Flight {
    int ticks=0,q=0,last=0,pair=0,brushed=0;
    float height=99999, miss=1e9;
    int closestTick=0,closestQ=0;
    M closest{};
    void touch(int,float r,int w,float,float,float){
        if(r==50&&last==903&&(w==1034||w==1038))pair=w;
        last=w;
    }
    int trace(M &m,int a,int b,int end=30,float vy=0){
        for(int k=1;k<=end;k++){
            ticks=k;
            last=0;wall(m.x,m.y+60,m.z,50,0,*this);
            last=0;wall(m.x,m.y+30,m.z,24,0,*this);
            int angle=k<=3?a:b;
            m.s+=m.s<0?.35f:-.35f;
            float side=0;
            if(angle>=0){m.s+=cs(angle)*1.5f;side=sn(angle)*10.f;}
            m.s+=m.s<0?2.f:-1.f;
            float vx=m.s*sn(m.a)+side*cs(m.a), vz=m.s*cs(m.a)-side*sn(m.a);
            bool knock=false;
            for(q=1;q<=4;q++){
                m.x+=vx*.25f;m.y+=vy*.25f;m.z+=vz*.25f;
                last=0;int up=wall(m.x,m.y+150,m.z,50,q,*this);
                last=0;wall(m.x,m.y+30,m.z,50,q,*this);
                float h=0;
                m.f=floorAt(m.x,m.y,m.z,h);
                if(!m.f)return -1;
                float dx=m.x-919,dy=m.y+2267,dz=m.z+5544;
                float d=dx*dx+dy*dy+dz*dz;
                if(d<miss){miss=d;closest=m;closestTick=ticks;closestQ=q;}
                if(m.f==1033){brushed++;height=min(height,m.y-h);}
                if(m.y<=h){m.y=h;return m.f;}
                if(up&&abs(int(s16(ts[up].ang-m.a)))>0x6000)knock=true;
            }
            if(knock)return -2;
            if(m.y<-2437)return -3;
            vy=max(-75.f,vy-4.f);
        }
        return 0;
    }
};
