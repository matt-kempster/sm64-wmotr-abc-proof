// Exact steering restrictions for a freefall step handing off its vector.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
using namespace flight;
int main(){
    init();indexCeilings();
    int face=-13863,down=angle(ts[1033].z,ts[1033].x);
    printf("downhill %d normal %.9f\n",down,ts[1033].y);
    assert(.2923717f<=ts[1033].y&&ts[1033].y<.9998477f);
    for(int f=-13872;f<=-13857;f++){
        assert(abs(int(s16(down-f)))<16384);
        assert(sn(f)==sn(face)&&cs(f)==cs(face));
        assert(cs(f+16384)==cs(face+16384));
    }
    float minmag=1;
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        float x=raw(i),y=raw(j),m=min(64.f,sqrtf(x*x+y*y))/64.f;
        // The normal controller coefficient is m*m. Also allow squish.
        if(m)minmag=min(minmag,m*m*.25f);
    }
    const float lo=268.1954345703125f,hi=268.25f;
    assert(lo*cs(face)>32&&hi*cs(face)<64);
    float least=100;
    int aligned=0;
    for(int d=-32768;d<32768;d+=16){
        float change=minmag*sn(d)*10.f*cs(face+16384);
        if(change==0){
            assert(d==-32768||d==0);
            aligned++;
        }else least=min(least,abs(change));
    }
    assert(aligned==2&&least>ldexpf(1.f,-19));
    printf("Z [%.9f,%.9f] smallest nonzero change %.12f vs half spacing %.12f\n",
           lo*cs(face),hi*cs(face),least,ldexpf(1.f,-19));
    auto step=[](float v,int coef){return ((v-.35f)+coef*1.5f)-1.f;};
    for(auto v:{lo,268.20782470703125f,268.246978759765625f,hi}){
        printf("landing %.12f preceding forward, neutral, back",v);
        for(int c:{1,0,-1}){
            float w=(v+1.f-c*1.5f)+.35f;
            assert(step(w,c)==v&&step(nextafterf(w,-INFINITY),c)<v&&step(nextafterf(w,INFINITY),c)>v);
            printf(" %.12f",w);
        }
        puts("");
    }
    float peak=-2348.819091796875f+3000;
    printf("peak without >3000 loss %.9f\n",peak);
}
