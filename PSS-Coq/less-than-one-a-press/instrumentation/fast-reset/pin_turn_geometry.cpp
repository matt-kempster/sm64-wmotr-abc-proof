// Backwards search for the LAST horizontal wall push into the
// airborne leg over 1541. Float intervals enclose motion.h operations.
#include "../late-1042/search/motion.h"
struct I {
    float l,h;
    I(float a):l(a),h(a){}
    I(float a,float b):l(a),h(b){}
    bool meets(I b)const{return l<=b.h&&h>=b.l;}
    float w()const{return h-l;}
};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator*(I a,float b){return b>=0?I(a.l*b,a.h*b):I(a.h*b,a.l*b);}
I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
struct Block{I x,z; vector<Tri*>* walls;};
vector<Block> blocks;
void setup(){
    init();
    for(int k=0;k<dim*dim;k++){
        if(grid[k].w.empty())continue;
        // Integer truncation toward zero. Deliberately include neighboring endpoints.
        float x=((k%dim)<<bits)-8192,z=((k/dim)<<bits)-8192;
        blocks.push_back({{x-1,x+(1<<bits)},{z-1,z+(1<<bits)},&grid[k].w});
    }
}
struct Step {
    I x,y,z;
    void show()const{printf(" x[%.3f,%.3f] y[%.3f,%.3f] z[%.3f,%.3f]",x.l,x.h,y.l,y.h,z.l,z.h);}
};
// Apply every possible hit, in mesh order. All tests see the initial
// X,Z of the query, even if earlier triangles also push the result.
bool image(Step a,float radius,const vector<Tri*>& list,Step want,bool loud=false){
    auto [x,y,z]=a;
    vector<pair<I,I>> outputs{{x,z}};
    bool pushed=false;
    for(auto t:list){
        if(y.l>t->high||y.h<t->low)continue;
        I d=x*t->x+y*t->y+z*t->z+t->o;
        if(d.l>radius||d.h< -radius)continue;
        bool sure=d.l>=-radius&&d.h<=radius&&y.h<=t->high&&y.l>=t->low;
        I p=t->proj?z*(-1):x;
        bool skip=false;
        for(int j=0;j<3;j++){
            I side=(t->h[j]-y)*t->du[j]-(t->u[j]-p)*t->dh[j];
            if(!t->pos)side=side*(-1);
            if(side.l>0){skip=true;break;}
            if(side.h>0)sure=false;
        }
        if(skip)continue;
        I push=radius-I(max(-radius,d.l),min(radius,d.h));
        int n=outputs.size();
        for(int k=0;k<n;k++){
            auto p=outputs[k];
            if(!sure)outputs.push_back(p);
            outputs[k]={p.first+push*t->x,p.second+push*t->z};
        }
        pushed=true;
        if(loud)printf(" %d%c",t->id,sure?'!':'?');
    }
    if(pushed)for(auto &o:outputs)if(o.first.meets(want.x)&&o.second.meets(want.z))return true;
    return false;
}
bool witness(Step a,float r,const vector<Tri*>& list,Step want,int depth=0){
    if(!image(a,r,list,want))return false;
    Step b=a;
    I *p,*q;
    if(a.x.w()>=a.y.w()&&a.x.w()>=a.z.w()){p=&a.x;q=&b.x;}
    else if(a.z.w()>=a.y.w()){p=&a.z;q=&b.z;}
    else {p=&a.y;q=&b.y;}
    float m=(p->l+p->h)*.5f;
    if(depth>=36||m<=p->l||m>=p->h){
        printf(" candidate r%.0f",r);a.show();image(a,r,list,want,true);puts("");
        return true;
    }
    p->h=m;q->l=m;
    return witness(a,r,list,want,depth+1)||witness(b,r,list,want,depth+1);
}
bool last(Step want,float up,float radius){
    for(auto &b:blocks)if(witness({b.x,want.y+up,b.z},radius,*b.walls,want))return true;
    return false;
}
I delta(bool X,int heading,int allowance,I speed){
    I vel(1e6,-1e6);
    for(int a=heading-allowance;a<=heading+allowance;a+=16){
        auto trig=X?sn:cs;
        vel=hull(vel,speed*trig(a)+I(-10,10)*trig(a+16384));
    }
    // Allow more than one position ULP for backwards reconstruction.
    return vel*.25f+I(-.002f,.002f);
}
struct Target {const char *name; Step pos; I speed; float vy;};
bool corridor(Target t,bool bounce,int extra=0,bool loud=false){
    Step p=t.pos;
    // 18-update landing -> +36 rebound. Compare an ordinary departure at 0.
    int n=(bounce?36-t.vy:-t.vy)/4;
    for(int k=0;k<=4*n;k++){
        bool atStart=(k==4*n);
        if(loud || k==4||atStart){printf(" q-%d",k);p.show();puts("");}
        if(last(p,30,50)||last(p,150,50)|| (!(k%4)&&(last(p,60,50)||last(p,30,24)))){
            printf(" unresolved at q-%d",k);p.show();puts("");return false;
        }
        if(atStart)break;
        int prev=k/4;
        int allowance=extra+(bounce?prev*512:0);
        I speed=t.speed+I(-.16f*prev,2.86f*prev);
        p.x=p.x-delta(true,-24368,allowance,speed);
        p.z=p.z-delta(false,-24368,allowance,speed);
        p.y=p.y-((t.vy+4*(prev+1))*.25f)+I(-.002f,.002f);
    }
    return true;
}
// Outer hull of preimages. Retain the entire no-contact rectangle.
void boxes(Step a,float radius,const vector<Tri*>& list,Step want,Step &result,int depth=0){
    if(!image(a,radius,list,want))return;
    if(a.x.l>=result.x.l&&a.x.h<=result.x.h&&a.z.l>=result.z.l&&a.z.h<=result.z.h)return;
    if(depth>=16){
        result.x=hull(result.x,a.x);result.z=hull(result.z,a.z);return;
    }
    Step b=a;
    if(a.x.w()>a.z.w())a.x.h=b.x.l=(a.x.l+a.x.h)*.5f;
    else a.z.h=b.z.l=(a.z.l+a.z.h)*.5f;
    boxes(a,radius,list,want,result,depth+1);
    boxes(b,radius,list,want,result,depth+1);
}
void backward(Step &result,float up,float radius){
    const Step want=result;
    for(auto &b:blocks)boxes({b.x,want.y+up,b.z},radius,*b.walls,want,result);
}
// Integer-truncated floor positions. Deliberately ignore first-match order.
set<int> supports(Step p,bool bounce){
    set<int> out;
    for(auto &t:ts)if(t.id && t.y>.01f && (!bounce || t.y>=.9848077f)){
        auto a=t.v[0],b=t.v[1],c=t.v[2];
        I x(max(p.x.l-1,float(min({a.x,b.x,c.x}))),min(p.x.h+1,float(max({a.x,b.x,c.x}))));
        I z(max(p.z.l-1,float(min({a.z,b.z,c.z}))),min(p.z.h+1,float(max({a.z,b.z,c.z}))));
        if(x.l>x.h||z.l>z.h)continue;
        bool hit=true;
        for(int j=0;j<3;j++){
            double best=t.k[j]+double(t.dz[j])*(t.dz[j]>=0?x.h:x.l)-double(t.dx[j])*(t.dx[j]>=0?z.l:z.h);
            if(best<0)hit=false;
        }
        I h=(x*t.x+z*t.z+t.o)*(-1);
        h={h.l/t.y,h.h/t.y};
        if(hit&&h.meets(p.y))out.insert(t.id);
    }
    return out;
}
bool direct(Target t,float bounce,int phase,int dyaw=0,bool verbose=true){
    // Last movement has phase 1..4 quarters. Work from unsnapped Y.
    // bounce is the launch speed after a bounce, or zero for a plain drop.
    Step p=t.pos;
    int n=(bounce-t.vy)/4;
    for(int k=0;k<=4*n+phase;k++){
        bool atStart=k==4*n+phase;
        bool body=k>=phase&&(k-phase)%4==0;
        if(body){backward(p,30,24);backward(p,60,50);}
        if(atStart)break;
        backward(p,30,50);
        backward(p,150,50);
        int prev=k<phase?0:1+(k-phase)/4;
        int allowance=dyaw+(bounce?max(0,prev-1)*512:0);
        I speed=t.speed+I(-.16f*prev,2.86f*prev);
        p.x=p.x-delta(true,-24368,allowance,speed);
        p.z=p.z-delta(false,-24368,allowance,speed);
        p.y=p.y-((t.vy+4*prev)*.25f)+I(-.002f,.002f);
    }
    if(verbose){printf(" direct vy%g init%g phase%d dyaw%d",t.vy,bounce,phase,dyaw);p.show();puts("");}
    if(!bounce){
        backward(p,60,50);backward(p,30,24);
        p.x=p.x+I(-130,130);p.z=p.z+I(-130,130);
    }
    p.y=p.y+I(-1,1);
    auto live=supports(p,bounce>0);
    if(!live.empty()){
        printf(" support vy%g init%g q%d yaw+-%d",t.vy,bounce,phase,dyaw);p.show();
        for(auto i:live)printf(" %d",i);
        puts("");
    }
    return live.empty();
}
// A final clean quarter at -16 or gentler would already be under the
// previous live road. Check that the pre-update body poll cannot bridge it.
void gentle(Target t){
    Step p=t.pos;
    assert(!last(p,30,50)&&!last(p,150,50));
    p.x=p.x-delta(true,-24368,128,t.speed);
    p.z=p.z-delta(false,-24368,128,t.speed);
    p.y=p.y+I(-.002f,4.002f);
    assert(!last(p,60,50)&&!last(p,30,24));
    float minGap=1e6f;
    for(int i=int(p.x.l);i<=int(p.x.h);i++)for(int j=int(p.z.l);j<=int(p.z.h);j++){
        for(int y=int(p.y.l);y<=int(p.y.h);y++){
            float h;
            int f=floorAt(i,y,j,h);
            assert(f==1220||f==1541);
            minGap=min(minGap,h-p.y.h);
        }
    }
    printf("previous gentle");p.show();printf(" below at least %.8f\n",minGap);
    assert(minGap>0);
}
#ifndef PIN_TURN_GEOMETRY_LIBRARY
int main(){
    setup();
    Target cases[]={
        {"close",{2172.88720703125f,-1863,-2103.712646484375f},305.70245361328125f,-20},
        {"shift",{2178.4287109375f,-1863,-2102.978515625f},307.028564453125f,-20},
        {"short",{2199.21484375f,-1875.6053466796875f,-2124.6103515625f},307.028564453125f,-16},
        {"band",{{2172,2200},{-1876,-1863},{-2126,-2097}},{290,320},-20},
        {"short-band",{{2172,2200},{-1876,-1863},{-2126,-2097}},{290,320},-16}
    };
    for(auto t:cases)for(bool b:{false,true}){
        printf("%s %d\n",t.name,b);
        bool pass=corridor(t,b);printf("clear %d\n",pass);
    }
    int count=0,excluded=0;
    for(int v:{-32,-28,-24,-20,-36,-40,-44,-48,-52,-56,-60,-64,-68,-72}){
        Target t{"touch",{{1460,1466},{-1948,-1942},{-2787,-2782}}, {301,303},float(v)};
        if(v==-32)gentle(t);
        for(int b:{0,28,32,36})for(int q=1;q<=4;q++){
            if(b&&((b-v)/4+b/2<30||v< -36))continue;
            count++;excluded+=direct(t,b,q,128,q==1&&(v==-28||v==-32));
        }
    }
    printf("excluded %d of %d\n",excluded,count);
    assert(excluded==96&&count==96);
    int capped=0;
    for(float v:{-18.5f,-22.5f,-26.5f,-30.5f,-34.5f}){
        Target t{"after cap",{{1460,1466},{-1948,-1942},{-2787,-2782}}, {301,303},v};
        for(int q=1;q<=4;q++)capped+=direct(t,37.5f,q,128,false);
    }
    printf("capped rebound excluded %d of 20\n",capped);
}
#endif
