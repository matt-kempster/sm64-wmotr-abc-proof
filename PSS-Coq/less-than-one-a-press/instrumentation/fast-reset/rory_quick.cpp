// Geometry only. One downhill ground quarter from a supported position,
// followed by the initial collision queries and one freefall update.
// All terminal candidates need JP replay including the action transition.
#include "../late-1042/search/motion.h"
struct Result {
    int64_t sampled=0,off=0,tried=0,land=0,on1541=0,goal=0,pushed=0;
    double nearest=1e6;
    float maximum=0;
    void run(float x,float z,int yaw,float speed,int verbose=0){
        float h;
        int fl=floorAt(x,-1940,z,h);
        if(fl!=1220 && fl!=1541 && fl!=1584 && fl!=1583)return;
        sampled++;
        float vx=speed*sn(yaw),vz=speed*cs(yaw);
        float u=x+ts[fl].y*(vx*.25f),w=z+ts[fl].y*(vz*.25f);
        wall(u,h+30,w,24,0);wall(u,h+60,w,50,0);
        float g;
        if(!floorAt(u,h,w,g)||h<=g+100)return;
        air(u,h,w,speed,yaw,verbose,fl,x,z);
    }
    void air(float u,float h,float w,float speed,int yaw,int verbose=0,int fl=0,float x=0,float z=0){
        off++;
        float g,r=u,t=w;
        wall(r,h+60,t,50,0);wall(r,h+30,t,24,0);
        for(int input=-1;input<16;input++){
            float a=speed+(speed<0?.35f:-.35f),b=0;
            if(input>=0){
                a+=cs(input*4096)*1.5f;
                b=sn(input*4096)*10.f;
            }
            a+=a<0?2.f:-1.f;
            float dx=a*sn(yaw)+b*sn(yaw+16384);
            float dz=a*cs(yaw)+b*cs(yaw+16384);
            float X=r,Z=t;
            bool push=r!=u || t!=w;
            tried++;
            for(int q=1;q<=4;q++){
                X+=dx*.25f;Z+=dz*.25f;
                push|=wall(X,h+150,Z,50,q)!=0;
                push|=wall(X,h+30,Z,50,q)!=0;
                int target=floorAt(X,h,Z,g);
                if(!target)break;
                if(h>g)continue;
                land++;
                if(target==1541)on1541++;
                if(target!=1541||X<1456||X>1520||Z< -2811||Z> -2750)break;
                goal++;
                double cost=fabs(yaw+24368)+fabs(speed-307.030884)*24;
                if(speed>maximum){
                    maximum=speed;
                    if(verbose==2)printf("fastest %g from %d %.7f %.7f %.7f yaw %d stick %d q %d dest %.7f %.7f %.7f\n",speed,fl,x,h,z,yaw,input,q,X,g,Z);
                }
                if(cost<nearest){
                    nearest=cost;
                    if(verbose==1)printf("best %g from %d %.7f %.7f %.7f yaw %d speed %.7f ground %.7f %.7f air %.7f %.7f stick %d q %d dest %.7f %.7f %.7f vel %.7f %.7f\n",cost,fl,x,h,z,yaw,speed,u,w,r,t,input,q,X,g,Z,dx,dz);
                }
                break;
            }
            pushed+=push;
        }
    }
    void report(){
        printf("supported %lld drops %lld air %lld landed %lld on1541 %lld target %lld with_push %lld\n",
            (long long)sampled,(long long)off,(long long)tried,(long long)land,(long long)on1541,(long long)goal,(long long)pushed);
    }
};
int main(int argc,char **argv){
    init();
    if(argc==2){
        // Replay the first air step of the floor 982 calculator outputs.
        Result fast;
        ifstream f(argv[1]);
        int b,k,n,yaw,fl,prev,last;
        float x,y,z,v,dx,dz;
        while(f>>b>>k>>n>>x>>y>>z>>v>>yaw>>fl>>prev>>last>>dx>>dz){
            if(y< -2024)continue;
            fast.air(x,y,z,v,yaw);
        }
        fast.report();
        assert(fast.off==351761);
        return 0;
    }
    // Aim the first ground step just beyond the edge of 1541.
    Result edge;
    for(int v=280;v<=400;v++)
    for(int a=-27392;a<=-21248;a+=16)
    for(float p: {1454.99f,1455.25f,1455.99f})
    for(float z: {-2760.f,-2760.25f,-2761.f,-2762.f,-2765.f,-2770.f,-2785.f})
        edge.run(p-.25f*ts[1541].y*v*sn(a),z,a,v,2);
    edge.report();
    Result exact,near,slow;
    for(int x=1456*16;x<=1560*16;x++)
        for(int z=-2860*16;z<=-2700*16;z++)
            exact.run(x/16.f,z/16.f,-24368,307.030884f,1);
    exact.report();
    for(int v: {307,300,310,320,330,340,350,360,370,380,390,400,290,280,270,250,230,210,190,170,150,130,110,90})
    for(int a=-24368-20*128;a<=-24368+20*128;a+=128)
    for(int x=1450;x<=1559;x++)
    for(int z=-2860;z<=-2700;z++)
        (v>=280?near:slow).run(x,z,a,v,1);
    near.report();slow.report();
    assert(edge.goal==3453 && edge.maximum==289);
    assert(exact.tried==18541016 && exact.land==0);
    assert(near.goal==39 && slow.goal==409);
}
