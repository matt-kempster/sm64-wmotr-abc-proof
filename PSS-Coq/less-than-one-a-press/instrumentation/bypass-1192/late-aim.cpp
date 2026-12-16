// Diagnostic only. Start at genuine turn positions, grant two facings.
// The two inner triangles share a plane. Log them separately.
#include "../late-1042/search/motion.h"
struct Pair{
    int seen=0,q=0,inner=0;
    void step(int,float,float,float,int,float,float){seen=0;}
    void touch(int k,float r,int w,float,float,float){
       if(k&&r==50&&seen&&(w==1034||w==1038)){q=k;inner=w;}
       seen=k&&r==50&&w==903;
    }
};
int advance1(M &m,Pair &obs,int brake){
    if(!brake)return frame(m,obs);
    wall(m.x,m.y+60,m.z,50,0,obs);
    wall(m.x,m.y+30,m.z,24,0,obs);
    float h;
    int f=floorAt(m.x,m.y,m.z,h);
    if(f<1506||f>1511)return -2;
    auto &t=ts[f];
    float slope=5.3f*sqrtf(t.x*t.x+t.z*t.z);
    m.s+=m.s<0?.4f:-.4f;
    m.s+=abs(int(s16(t.ang-m.a)))<0x4000?slope:-slope;
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
    int w=0;
    for(int q=1;q<=4;q++){
        m.x+=ts[f].y*(vx*.25f);
        m.z+=ts[f].y*(vz*.25f);
        obs.step(q,m.x,m.y,m.z,f,vx,vz);
        wall(m.x,m.y+30,m.z,24,q,obs);
        w=wall(m.x,m.y+60,m.z,50,q,obs);
        f=floorAt(m.x,m.y,m.z,h);m.f=f;
        if(f&&m.y>h+100)return -1;
        if(f<1506||f>1511)return -2;
        m.y=h;
    }
    if(w){
        int diff=abs(int(s16(ts[w].ang-m.a)));
        if(diff<10922||diff>21845)return -2;
    }
    return 0;
}

// Modes 0, 1 and 2 keep the measured negative speed. Mode 3 grants
// a higher magnitude as well. For modes 1/2, see near-charge/road.cpp.
void survey(int index,int mode) {
    const M start=index
        ? M{1654.664306640625,-2278.462646484375,-6197.65478515625,-308.556365966796875,29856,1507}
        : M{1662.9776611328125,-2277.100830078125,-6202.560546875,-308.985321044921875,20476,1507};
    const bool extra = mode==3;
    long all=0,hits=0,air=0,upper34=0,upper38=0;
    #pragma omp parallel for collapse(2) schedule(dynamic,64) reduction(+:all,hits,air,upper34,upper38)
    for(int l=0;l<=(extra?13*128:0);l++){
        for(int a=(extra?16512:0);a<=(extra?32752:32768);a+=16){
            M b=start;
            b.a=s16(a);
            if(extra)b.s=-310.f-l/128.f;
            for(int t=1;t<=3;t++){
                Pair obs;
                if(advance1(b,obs,mode==2)!=0)break;
                if(b.z> -5400||b.x<900)break;
                int low=16000,high=21504;
                if(extra){
                    if(b.x<993||b.z> -5614)continue;
                    int goal=angle(b.z+5600.55f,b.x-919.f);
                    low=max(17840,(goal-120)/16*16);
                    high=min(20272,goal+128);
                }
                for(int j=low;j<=high;j+=16){
                    M p=b;
                    p.a=j;
                    all++;
                    for(int k=t+1;k<=5;k++){
                        Pair r;
                        int w=advance1(p,r,mode==1||mode==2);
                        if(r.q){
                            hits++;
                            if(w==-1)air++;
                            if(w==-1&&p.x>=919){
                                if(r.inner==1034)upper34++;else upper38++;
                                #pragma omp critical
                                {
                                    printf("pair %d %d %d %d %d %d %d",1190+index,l,a,t,j,k,r.q);
                                    b.print(); p.print(); printf(" %d %d\n",r.inner,mode);
                                }
                            }
                        }
                        if(w)break;
                    }
                }
            }
        }
    }
    fprintf(stderr,"%d mode %d trials %ld hit %ld air %ld exits34 %ld exits38 %ld\n",
            1190+index,mode,all,hits,air,upper34,upper38);
}

int main(){
    init();
    for(int i:{0,1})for(int mode:{0,1,2,3})survey(i,mode);
}
