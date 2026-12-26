// Braking on the straight 1220 / 1541 strip only, including the corner at 894 / 1050.
#include "../late-1042/search/motion.h"
struct Pin {
    bool loud=false;
    int last=0, quarter=-1, pairs=0;
    float radius=0;
    void touch(int q,float r,int t,float x,float z,float y){
        if(q && quarter==q && r==radius && last==894 && t==1050)pairs++;
        last=t;quarter=q;radius=r;
        if(loud)printf(" touch %d %d r%.0f (%.7f %.7f %.7f)\n",q,t,r,x,y,z);
    }
};
bool deck(int i){return i==1220||i==1541;}
int update(M &m,Pin& p){
    wall(m.x,m.y+60,m.z,50,0,p);
    wall(m.x,m.y+30,m.z,24,0,p);
    float h;int fl=floorAt(m.x,m.y,m.z,h);
    if(!deck(fl)) return -2;
    m.s-=.4f;
    m.s+=5.3f*fabsf(ts[fl].z);
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
    int u=0;
    for(int q=1;q<=4;q++){
        float x=m.x+ts[fl].y*(vx*.25f),z=m.z+ts[fl].y*(vz*.25f);
        if(p.loud)printf(" proposed %d (%.7f %.7f)\n",q,x,z);
        wall(x,m.y+30,z,24,q,p);u=wall(x,m.y+60,z,50,q,p);
        if(p.loud)printf(" end %d (%.7f %.7f)\n",q,x,z);
        fl=floorAt(x,m.y,z,h);
        if(!fl)return -2;
        m.x=x;m.z=z;m.f=fl;
        if(m.y>h+100.f)return -1;
        m.y=h;
        if(!deck(fl))return -2;
    }
    if(u){
        int d=abs(int(s16(ts[u].ang-m.a)));
        if(d<0x2AAA||d>0x5555)return -3;
    }
    return 0;
}
M start(float s,int a=-24075){return {1998.169677734375f,-1895.657470703125f,-2315.4619140625f,s,a,1541};}
int trial(M &m,float target,int loud=0){
    int i=0;
    do {
        Pin p;p.loud=loud>i;
        int r=update(m,p);i++;
        if(p.loud){printf("frame %d %d",i,r);m.print();printf("\n");}
        if(r) return i*-1;
    } while(m.s<target && i<3200);
    return i;
}
#ifndef PSS_RORY_STRIP_LIBRARY
int main(){
    init();
    // Test only the first quarter of 547, starting at the end of sample 546.
    // All 16 facings within each bin give identical velocity components.
    int first=0;
    for(int a=-32768;a<32768;a+=16){
        M m={1479.9661865234375f,-1942.6053466796875f,-2786.14453125f,
             71.40007019042969f,a,1541};
        Pin p;
        wall(m.x,m.y+60,m.z,50,0,p);
        wall(m.x,m.y+30,m.z,24,0,p);
        m.s-=.4f;
        m.s+=5.3f*fabsf(ts[1541].z);
        float x=m.x+ts[1541].y*((m.s*sn(a))*.25f);
        float z=m.z+ts[1541].y*((m.s*cs(a))*.25f);
        wall(x,m.y+30,z,24,1,p);
        wall(x,m.y+60,z,50,1,p);
        first+=p.pairs>0;
    }
    printf("sample 547 first-quarter pairs %d / 4096\n",first);
    for(float s:{295.65118408203125f,295.651214599609375f}){
        M edge=start(s);
        printf("local edge %.9f\n",s);
        trial(edge,296.f,3);
    }
    M v=start(295.8f);
    trial(v,296.3f,4);
    for(float s:{315.1f,300.f,295.8f,295.79f,295.f,294.f,290.f,280.f,275.f,270.f,260.f,250.f,240.f,230.f,220.f,200.f,180.f,160.f,140.f,100.f,80.f,60.f,40.f,20.f,1.f}){
        M a=start(s);
        int n=trial(a,500.f);
        printf("%g %d",s,n);a.print();printf("\n");
    }
    int a=0,b=0;
    for(int j=10;j<=3151;j++){
        M m=start(j*.1f);
        int i=trial(m,315.1f);
        if(i>0 && m.x>1478 && m.x<1481 && m.z<-2785 && m.s>=315.1f){
            if(!a)printf("first %.2f %d\n",j*.1f,i);
            if(!b)b=j;
            a++;
        }else if(b){printf("band %.1f %.1f\n",b*.1f,(j-1)*.1f);b=0;}
    }
    if(b)printf("band %.1f 315.1\n",b*.1f);
    printf("count %d\n",a);
    // Try points on the incoming ray at multiples of the grounded quarter-step.
    // Sample one yaw per 16-unit sine-table bin. The check uses that exact yaw.
    int best=999;
    for(int yaw=-26944;yaw<=-22144;yaw+=16){
        int low=999;
        for(int speed=180;speed<=315;speed++){
            M m=start(speed,yaw);
            m.x=1479.9991455f;m.z=-2786.1645508f;m.y=-1942.6053467f;
            if(trial(m,315.1f)>0 && m.x>1478 && m.x<1481 && m.z<-2785){
                if(best>speed){
                    best=speed;printf("record %d %d\n",yaw,best);
                }
                low=speed;break;
            }
        }
        if(low<=291 || yaw==-24080)printf("stable %d %d\n",yaw,low);
    }
    for(int yaw=-24768;yaw<=-23936;yaw+=16){
        for(int speed=276;speed<=303;speed++){
            bool done=false;
            for(int i=0;i<6 && !done;i++){
                M m=start(speed,yaw);
                m.x=1450.f-2.5f*ts[1541].y*speed*sn(yaw)+i*1.f;
                m.z=-2811.f-2.5f*ts[1541].y*speed*cs(yaw);
                m.y=ts[1541].floor(int(m.x),int(m.z));
                M n=m;
                int j=trial(n,315.1f);
                if(j>0 && n.x>1478 && n.x<1481 && n.z<-2785){
                    printf("incoming %d %d",yaw,j);m.print();n.print();printf("\n");done=true;
                }
            }
            if(done)break;
        }
    }
}
#endif
