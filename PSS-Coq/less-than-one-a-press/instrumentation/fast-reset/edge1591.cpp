// Interval coverage of immediate restarts after the JP bounce on 1597.
// Grant independent X/Z displacements between quarters and every wall
// subset allowed by the static calculator. Do not require a later heading.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main bend1597_main
#include "leadbend.cpp"
#undef main
#pragma GCC diagnostic pop
namespace edge {
using namespace bend;
// Ordinary static motion only. No vertical impulse or interrupted
// quarters. The first calculation starts from a spent 1597 bounce
// and takes an immediate landing, a fresh ground launch, a bounce
// and another landing in four consecutive movements. A survivor in
// the 'flying' rows or a final landing still on 1597 lies outside
// the 1591/1592 exclusion. A second calculation starts at a fresh
// launch cuboid near the later JP three-launch sequence.
// CSV gives enclosing binary32 endpoints for the forward passes.
// Backward rows list integer query positions, each including the
// entire unit square through the predecessor of the next integer.
Span times(Span a,Span b){Span w=a*b.l;w.add(a*b.h);return w;}
Span divby(Span a,Span b){
    assert(b.l>0);
    Span w;
    for(float x:{a.l,a.h})for(float y:{b.l,b.h})w.add(x/y);
    return w;
}
Span length(Region v){
    Span s=times(v.x,v.x)+times(v.z,v.z);assert(s.l>0);
    return {sqrtf(s.l),sqrtf(s.h)};
}
Region aligned(int lo,int hi,Span speed){
    Region r;
    for(int y=lo&~15;y<=hi;y+=16)r.add({speed*sn(y),speed*cs(y)});
    return r;
}
struct Ground{
    Region vel;
    Span speed;
    float gain=1e6;
};
Ground slide(int lo,int hi,Span speed,int id){
    Ground r;
    auto &t=ts[id];
    assert(id<1782&&id!=1652);
    float a=10.f*sqrtf(t.x*t.x+t.z*t.z);
    // Grant all normalized lateral stick magnitudes in [-1,1],
    // independent of the forward component and of the camera.
    Span loss(.98f-(.5f+.5f*speed.h/100.f)*.02f,1.f);
    for(int y=lo&~15;y<=hi;y+=16)
    for(float s=speed.l;s<=speed.h;s+=1.f)
    for(int m=-16;m<16;m++){
        Span k(m/16.f,(m+1)/16.f);
        Span b(s,min(s+1,speed.h));
        Region v{b*sn(y),b*cs(y)};
        Span old=length(v);
        v.x=v.x+times(v.z,k)*.05f;
        v.z=v.z-times(v.x,k)*.05f;
        Span now=length(v);
        v.x=times(divby(times(v.x,old),now)+a*sn(t.ang),loss);
        v.z=times(divby(times(v.z,old),now)+a*cs(t.ang),loss);
        r.vel.add(v);r.speed.add(length(v));
        r.gain=min(r.gain,(v.x*690+v.z*189).l);
    }
    return r;
}
struct P {Region p;Span y;int f;};
struct Volume{
    map<int,P> data;
    void add(P v){
        int key=v.f*1024*1024 + int(v.p.x.l/8)*1024+int(v.p.z.l/8);
        auto &p=data[key];
        p.p.add(v.p);p.y.add(v.y);p.f=v.f;
    }
    void show(string tag)const{
        map<int,P> by;
        for(auto &[k,p]:data){auto &t=by[p.f];t.p.add(p.p);t.y.add(p.y);}
        for(auto &[f,p]:by)
            printf("%s,%d,%.9g,%.9g,%.9g,%.9g,%.9g,%.9g\n",tag.c_str(),f,p.p.x.l,p.p.x.h,p.y.l,p.y.h,p.p.z.l,p.p.z.h);
    }
};
enum Kind {Body,AirStep,GroundStep};
void advance(const Volume &src,Volume &move,Volume &stop,Kind kind,Region delta={},float vy=0){
    Scan scan{0,0};Set a,b;
    for(auto &[k,p]:src.data){
        int id=p.f;
        Region u=p.p;
        Span y=p.y+vy;
        if(kind!=Body){
            float factor=kind==GroundStep?ts[id].y:1.f;
            u.x=u.x+delta.x*.25f*factor;u.z=u.z+delta.z*.25f*factor;
        }
        a.clear();b.clear();
        if(kind==GroundStep){
            scan.poll(u,y+30.f,24,0,false,a);
            for(auto &v:a)scan.poll(v.rect,y+60.f,50,0,false,b);
        }else{
            scan.poll(u,y+(kind==Body?60.f:150.f),50,0,false,a);
            for(auto &v:a)scan.poll(v.rect,y+30.f,kind==Body?24:50,0,false,b);
        }
        for(auto &v:b){
            Region box=v.rect;
            for(int x=int(box.x.l);x<=int(box.x.h);x++)
            for(int z=int(box.z.l);z<=int(box.z.h);z++){
                Region xy{box.x.clip(x,nextafterf(x+1,-INFINITY)),
                          box.z.clip(z,nextafterf(z+1,-INFINITY))};
                auto &list=grid[::box(x,z)].f;
                bool done=false;
                for(auto t:list)if(t->contains(x,z)){
                    float h=t->floor(x,z);
                    if(int(y.h)<h-78.f)continue;
                    if(kind==Body)move.add({xy,y,t->id});
                    if(kind==GroundStep){
                        if(y.h>h+100.f)stop.add({xy,y,t->id});
                        if(y.l<=h+100.f)move.add({xy,h,t->id});
                    }
                    if(kind==AirStep){
                        if(y.l<=h)stop.add({xy,h,t->id});
                        if(y.h>h)move.add({xy,y,t->id});
                    }
                    if(int(y.l)>=h-78.f){done=true;break;}
                }
                assert(done);
            }
        }
    }
}
Volume body(const Volume &v){Volume m,n;advance(v,m,n,Body);return m;}
Volume air(string name,const Volume &v,Region vel,float vy){
    Volume m=body(v),land;
    for(int q=1;q<=4&&!m.data.empty();q++){
        Volume next,contact;
        advance(m,next,contact,AirStep,vel,vy*.25f);
        contact.show(name+" q"+to_string(q));
        if(name.rfind("extra ",0)==0){
            assert(q==1&&next.data.empty()&&!contact.data.empty());
            for(auto &[k,p]:contact.data)assert(p.f==1591);
        }
        for(auto &[k,p]:contact.data){
            if(name=="first")assert(p.f==1597);
            if(name=="next"||name=="extra next")
                assert(ts[p.f].y>=.9848077f&&live(p.f));
        }
        for(auto &[id,p]:contact.data)land.add(p);
        m=next;
    }
    m.show(name+" flying");
    return land;
}
bool clear(int,int,float);
Volume ground(string name,const Volume& v,Ground g){
    fprintf(stderr,"%s ground speed [%f,%f]\n",name.c_str(),g.speed.l,g.speed.h);
    Volume m=v,jump;
    for(auto &[k,p]:m.data){
        assert(p.f==1597);
        for(int x=int(p.p.x.l);x<=int(p.p.x.h);x++)
        for(int z=int(p.p.z.l);z<=int(p.p.z.h);z++){
            if(!ts[p.f].contains(x,z))continue;
            float h=ts[p.f].floor(x,z),b;
            assert(clear(x,z,h)&&floorAt(x,h,z,b)==1597);
        }
    }
    for(int q=1;q<=4&&!m.data.empty();q++){
        Volume next,left;
        advance(m,next,left,GroundStep,g.vel);
        next.show(name+" foot"+to_string(q));
        left.show(name+" air"+to_string(q));
        for(auto &[id,p]:left.data)jump.add(p);
        m=next;
    }
    return jump;
}
int D(int x,int z){return 690*(x-5191)+189*(z-5215);}
struct Cell{
    int f;
    float h;
    unsigned open;
};
Cell atlas[400][530];
Cell& at(int x,int z){
    assert(x>=5191&&x<5591&&z>=4725&&z<5255);
    return atlas[x-5191][z-4725];
}
bool clear(int x,int z,float h){
    Span u(x,x+1),v(z,z+1),d;
    for(auto t:grid[::box(x,z)].w){
        if(classification(*t,u,{h+10,h+50},v,24,d)||
           classification(*t,u,{h+40,h+80},v,50,d)){
            fprintf(stderr,"Possible wall %d at %d %d %f\n",t->id,x,z,h);
            return false;
        }
    }
    return true;
}
void backward(){
    // Construct bounding cuboids around the next four steps. Any
    // qualifying launch must cross a road boundary, lose height
    // eligibility or include a wall push. Work back from those cases.
    for(int x=5191;x<=5553;x++)
    for(int z=4725;z<=5228;z++){
        for(auto t:grid[::box(x,z)].f)if(t->contains(x,z)){
            auto &c=at(x,z);c={t->id,t->floor(x,z),false};break;
        }
        // Both faces can cover the same boundary point. Allow
        // either incoming snapped height at that seam. Once the
        // following body poll runs, the first floor is selected.
        if(x<=5317&&z>=5025)for(int id:{1591,1592}){
            if(!ts[id].contains(x,z))continue;
            float h=ts[id].floor(x,z),selected;
            assert(D(x,z)>=0&&clear(x,z,h));
            assert(floorAt(x,h,z,selected)==at(x,z).f);
            assert(fabsf(h-selected)<.01f);
        }
    }
    for(int q=4;q>=0;q--){
        int active=0,open=0;
        float deltaLo=1e6,deltaHi=-1e6;
        Volume reached;
        for(int x=5191+21*q;x<=5317+59*q;x++)
        for(int z=5025-75*q;z<=5228-44*q;z++){
            if(D(x,z)<1300*q)continue;
            auto &p=at(x,z);
            if(q==0&&!ts[1591].contains(x,z)&&!ts[1592].contains(x,z))continue;
            if(p.f!=1591&&p.f!=1592)fprintf(stderr,"Unexpected floor %d at %d %d\n",p.f,x,z);
            assert(p.f==1591||p.f==1592);
            assert(clear(x,z,p.h));
            active++;
            reached.add({{float(x),float(z)},p.h,p.f});
            bool still=false;
            if(q<4)for(int u=21;u<=59;u++)for(int v=-75;v<=-44;v++){
                if(690*u+189*v<1300)continue;
                auto &dest=at(x+u,z+v);
                assert(dest.f==1591||dest.f==1592);
                float dh=dest.h-p.h;
                deltaLo=min(deltaLo,dh);deltaHi=max(deltaHi,dh);
                if(fabsf(dh)>19.f||(dest.open&(1u<<(q+1))))still=true;
            }
            if(still)p.open|=1u<<q;
            if(still)open++;
        }
        reached.show("backward "+to_string(q));
        fprintf(stderr,"backward %d active %d open %d",q,active,open);
        if(q<4){
            fprintf(stderr," hdiff [%f,%f]",deltaLo,deltaHi);
            assert(deltaLo>6.01f&&deltaHi<13.99f);
        }
        fprintf(stderr,"\n");
        assert(!open);
        if(!q)assert(active==20602);
    }
}
void flight(string label,const Volume &fresh,Span speed,int lo,int hi){
    // First movement with vy=0, then +2 on the spent-bounce update.
    // Fresh air steering costs are bounded by [-2.86,+.16] and ±513.
    auto bounce=air(label+"next",fresh,aligned(lo-513,hi+513,speed+Span(-2.86f,.16f)),0);
    auto final=air(label+"last",bounce,aligned(lo-1026,hi+1026,speed+Span(-5.72f,.32f)),2);
    bool interior=false;
    for(auto &[k,p]:final.data){
        if(p.f==1597)continue;
        assert(p.f==1591||p.f==1592);
        assert(p.p.x.l>=5191&&p.p.x.h<5318&&p.p.z.l>=5025&&p.p.z.h<5229);
        assert(p.y.l>-246&&p.y.h< -212);
        interior=true;
    }
    assert(interior);
}
void run(){
    init();
    puts("stage,floor,x_min,x_max,y_min,y_max,z_min,z_max");
    backward();
    Volume start;
    start.add({{5031.962890625f,5474.2734375f},-294.47930908203125f,1597});
    auto land=air("first",start,aligned(26184,27210,{314,318}),2);
    auto g=slide(26184,27210,{314,318},1597);
    auto fresh=ground("second",land,g);
    // The starting rebound has facing 26697. After an air update
    // and a ground update its new facing can shift by 513+512.
    flight("",fresh,g.speed,25672,27722);
    // Independent JP variant with an extra prior restart.
    Volume extra;
    extra.add({{{5192,5193},{5208,5209}},{-257,-256},1652});
    extra.show("extra launch");
    flight("extra ",extra,{311,312},27217,27217);
    for(int f:{1591,1592}){
        assert(ts[f].y>.989f&&ts[f].y<.992f);
        auto h=slide(24646,28748,g.speed+Span(-5.72f,.32f),f);
        auto [x,z]=h.vel;
        fprintf(stderr,"%d vx [%f,%f] vz [%f,%f] speed [%f,%f] min D gain %f\n",f,x.l,x.h,z.l,z.h,h.speed.l,h.speed.h,h.gain);
        assert(28748==27722+2*513&&g.speed.l<311&&g.speed.h>312);
        assert(x.l>87&&x.h<236&&z.l> -301&&z.h< -178&&h.gain>9100);
        // Allow 0.002 coordinate error on each quarter, then integer
        // truncation. D gain exceeds 1,300 even losing 690+189.
        assert(.989*87/4-.002>21&&.992*236/4+.002<59);
        assert(.992*301/4+.002<75&&.989*178/4-.002>44);
        assert(.989*9100/4-879*1.002>1300);
    }
}
}
#ifndef PSS_EDGE1591_LIBRARY
int main(){edge::run();}
#endif
