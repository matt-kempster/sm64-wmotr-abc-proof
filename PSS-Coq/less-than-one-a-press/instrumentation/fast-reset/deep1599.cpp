// At the 1599 join, replace the already-active death-plane slide by a
// live, selected slope. Allow facing and initial slide velocity to differ.
// This supplies an action and state, never a route into that state.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
struct Trial {
    M from;int stored;float h,mag;int input;
    M launch;
    void show(const char *name){
        printf("%s initial",name);from.print();
        printf(" heading %d delta %d floor %.9g under %.9g rel %d mag %.2f launch",
            stored,abs(int(s16(stored-from.a))),h,h-from.y,input,mag);
        launch.print();puts("");
    }
};
int main(){
    setup();indexCeilings();
    // Can a previous grounded endpoint enter these starts via the
    // next geometry poll's two wall passes? Undo lower, then upper.
    Step p{{5366,5400},{-353,-351},{6143,6166}};
    pre(p,30,24);pre(p,60,50);
    printf("before body");p.show();
    auto ids=supports(p,false);
    printf(" supports %zu",ids.size());for(int i:ids)printf(" %d",i);puts("");
    printf("angles");for(int f:{1597,1599,1600,1602})printf(" %d:%d",f,ts[f].ang);puts("");
    const M target{5372.38720703125f,-298.28045654296875f,6031.31494140625f,324.9126281738281f,-25813,1599};
    int count=0,begin=0,least=65536,anchored=0;
    float diff=1e6;
    Trial best{},shallow{},ordinary{};
    for(int sdir=0;sdir<65536;sdir+=16)
    for(int id:{1598,1599,1600,1601,1602,1603,1604})
    for(int rel:{0,16384,-16384,8192,-8192})
    for(float mag:{0.f,1.f}){
        if(mag==0&&rel)continue;
        auto &t=ts[id];
        float v=324.76263427734375f;
        M s{0,0,0,v,s16(sdir),id};
        for(int i=0;i<7;i++){
            Motion mv=slide303(s,rel,mag);
            if(mv.s!=v){s.s+=v-mv.s;continue;}
            int a=angle(mv.vz,mv.vx);
            int delta=s16(target.a-a);
            if(delta>15872||delta< -15871)break;
            int face=s16(target.a+(delta<0?-512:delta>0?512:0));
            mv.yaw=target.a;
            s.x=5422.5576171875f-t.y*(mv.vx*.25f);
            s.z=6095.197265625f-t.y*(mv.vz*.25f);
            if(!t.contains(int(s.x),int(s.z)))break;
            float h=t.floor(int(s.x),int(s.z));
            s.y=-352.f;
            if(h> -274)break;
            float height;int actual=floorAt(s.x,s.y,s.z,height);
            if(actual!=id)break;
            float x=s.x,z=s.z;
            if(wall(x,s.y+60,z,50,0)||wall(x,s.y+30,z,24,0))break;
            Entry e{};e.input=s;e.input.a=face;e.x=x;e.z=z;
            Contacts hits;Exit launch;
            if(!roll(e,mv,hits,launch)||launch.q!=1||launch.end.f!=1652)break;
            auto p=launch.end;
            if(p.x!=5422.5576171875f||p.z!=6095.197265625f)break;
            Air test{p};
            if(test.test(0)!=2||test.m.x!=target.x||test.m.z!=target.z||test.m.y!=target.y||test.m.s!=target.s||test.m.a!=target.a)break;
            Trial r{e.input,s.a,h,mag,rel,p};
            Step prior{x,s.y,z};
            pre(prior,30,24);pre(prior,60,50);
            if(!supports(prior,false).empty())anchored++;
            if(!count++)r.show("first");
            int spare=abs(int(s16(s.a-face)));
            if(spare<least){least=spare;best=r;}
            if(h-s.y<diff){diff=h-s.y;shallow=r;}
            if(abs(int(s16(t.ang-face)))<16384&&!begin++)ordinary=r;
            break;
        }
    }
    printf("%d exact contacts %d downhill %d prior supports\n",count,begin,anchored);
    if(count){best.show("least turn");shallow.show("least depth");}
    if(begin)ordinary.show("begin");
}
