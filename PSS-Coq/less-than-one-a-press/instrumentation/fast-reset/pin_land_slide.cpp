// First grounded slide after a freefall landing. Supplied motion only.
// Sweep a superset of possible sticks by decoupling the relative angle
// (including unknown stored slide yaw) and the controller magnitude.
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
#include "first_slide.h"
struct Row {
    long long count=0,fast=0;
    float top=0,mag=0;
    int d=0;
    Exit best{};
    Motion vel{};
    string hits;
    void note(float m,int a,Motion v,const Contacts&c,const Exit& e){
        count++;fast+=v.s>=301.060486f;
        if(top<v.s){
            top=v.s;mag=m;d=a;best=e;vel=v;hits=c.list(true);
        }
    }
};
Motion slide(const M& p,float side,int d,float mag){
    if(!side)return slide303(p,d,mag);
    float vx=p.s*sn(p.a)+side*sn(p.a+16384);
    float vz=p.s*cs(p.a)+side*cs(p.a+16384);
    float old=sqrtf(vx*vx+vz*vz);
    float f=cs(d);
    if(f<0)f*=.5f+.5f*p.s/100.f;
    float loss=.98f+mag*f*.02f;
    vx+=vz*mag*sn(d)*.05f;
    vz-=vx*mag*sn(d)*.05f;
    float angleSpeed=sqrtf(vx*vx+vz*vz);
    vx=vx*old/angleSpeed*loss;
    vz=(vz*old/angleSpeed+10.f*ts[p.f].z)*loss;
    int yaw=angle(vz,vx);
    return {vx,vz,sqrtf(vx*vx+vz*vz),p.a+clamp(int(s16(yaw-p.a)),-512,512)};
}
void scan(float x,float z,float speed,float side=0,int face=-24368) {
    float h;
    int f=floorAt(x,-1940,z,h);
    Entry p{};
    assert(startPoint(f,x,z,p)&&p.airClear);
    p.input.a=face;p.input.s=speed;
    set<float> mags;
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        auto dead=[](int v){return v<=-8?v+6:v>=8?v-6:0;};
        int a=dead(i),b=dead(j);
        float t=min(64.f,sqrtf(float(a*a+b*b)))/64.f;
        mags.insert(t*t);
    }
    map<int,Row> result;
    int64_t total=0;
    for(float mag:mags)for(int d=-32768;d<32768;d+=16){
        if(mag==0&&d!=-32768)continue;
        total++;
        Motion v=slide(p.input,side,d,mag);
        Exit e{};Contacts c{};
        bool airborne=roll(p,v,c,e);
        result[airborne?e.q:0].note(mag,d,v,c,e);
        if(airborne&&v.yaw==-23856)result[5].note(mag,d,v,c,e);
    }
    printf("side %.9g start",side);p.input.print();printf(" magnitudes %zu total %lld\n",mags.size(),(long long)total);
    for(auto&[q,r]:result){
        printf("q %d count %lld speed>=301.060486 %lld max %.10g norm %.9g angle %d vx %.12g vz %.12g hits %s",q,r.count,r.fast,r.top,r.mag,r.d,r.vel.vx,r.vel.vz,r.hits.c_str());
        if(q)r.best.end.print();puts("");
    }
    fflush(stdout);
}
int main(){
    init();indexCeilings();
    scan(1460,-2782,301.6285400390625f);
    scan(1460,-2782,301.6285400390625f,10);
    scan(1460,-2782,301.6285400390625f,-10);
    scan(1464,-2782,315.107086181640625f,0,-24075);
    scan(1480.003f,-2786.195f,307.180878f);
}
