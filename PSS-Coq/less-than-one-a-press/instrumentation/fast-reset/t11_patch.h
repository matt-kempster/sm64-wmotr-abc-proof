#pragma once
// Whole landing patch at one exact incoming speed. The table inputs and
// speed/yaw update are scalar. Only position is enclosed. Use the same
// binary32 operations in the same order, without contraction. An uncertain
// event can reject a program, never count as a certified match.
namespace patch1033 {
using namespace flight;
struct B {
    float l,h;
    B(float x):l(x),h(x){}
    B(float x,float y):l(x),h(y){assert(x<=y);}
    B operator+(B b)const{return {l+b.l,h+b.h};}
    B operator-(B b)const{return {l-b.h,h-b.l};}
    B operator*(float k)const{return k>=0?B(l*k,h*k):B(h*k,l*k);}
    B join(B b)const{return {min(l,b.l),max(h,b.h)};}
};
struct Position {
    B x,y,z;
    // Run each possible grid list on a superset of its positions.
    bool probe(int up,int r,int yaw,bool noTouch=false){
        if(!inrange(x.l,z.l)||!inrange(x.h,z.h))return false;
        if(box(x.l,z.l)==box(x.h,z.h))return list(box(x.l,z.l),up,r,yaw,noTouch);
        Position src=*this;
        bool first=true;
        for(int i=cell(src.x.l);i<=cell(src.x.h);i++)
        for(int j=cell(src.z.l);j<=cell(src.z.h);j++){
            Position q=src;
            if(!q.list(i+dim*j,up,r,yaw,noTouch))return false;
            x=first?q.x:x.join(q.x);z=first?q.z:z.join(q.z);first=false;
        }
        return true;
    }
    // All contacts see the original point. Include zero in a correction
    // if an edge test is undecided.
    bool list(int k,int up,int r,int yaw,bool noTouch){
        B rx=x,rz=z,h=y+up;
        bool originalX=true;
        for(auto t:grid[k].w){
            if(h.l>t->high||h.h<t->low)continue;
            B d=rx*t->x+h*t->y+rz*t->z+t->o;
            if(d.l>r||d.h< -r)continue;
            B p=t->proj?rz*(-1.f):rx;
            bool possible=true,certain=h.l>=t->low&&h.h<=t->high&&d.l>=-r&&d.h<=r;
            for(int j=0;j<3;j++){
                B edge=(B(t->h[j])-h)*t->du[j]-(B(t->u[j])-p)*t->dh[j];
                if(!t->pos)edge=edge*(-1.f);
                if(edge.l>0)possible=false;
                if(edge.h>0)certain=false;
            }
            if(!possible)continue;
            if(noTouch||(yaw!=65536&&abs(int(s16(t->ang-yaw)))>24576))return false;
            B force=B(r)-B(max(-float(r),d.l),min(float(r),d.h));
            if(!certain)force=force.join(0);
            // On the long west wall, repeated cancellation of X is
            // exact. In this binade X is a multiple of 1/2048. The
            // intermediate X+6869 and r-(X+6869) are smaller multiples
            // on the same grid, so the sum is exactly r-6869.
            if(originalX&&t->x==1&&t->y==0&&t->z==0&&t->o==6869&&
               rx.l>=-8192&&rx.h<=-4096&&(r==24||r==50)){
                B fixed=float(r-6869);
                x=certain?fixed:x.join(fixed);
            }else x=x+force*t->x;
            if(t->x!=0)originalX=false;
            z=z+force*t->z;
        }
        return true;
    }
    bool body(){return probe(60,50,65536)&&probe(30,24,65536);}
    // Check every integer column and height, retaining a hull of selected
    // heights. 0 means any support, positive means a specified triangle.
    bool floors(B& h,int need=0)const{
        if(!inrange(x.l,z.l)||!inrange(x.h,z.h)||
           x.h-x.l>4||z.h-z.l>4||y.h-y.l>4)return false;
        bool first=true;
        for(int i=int(x.l);i<=int(x.h);i++)
        for(int j=int(z.l);j<=int(z.h);j++)
        for(int k=int(y.l);k<=int(y.h);k++){
            float ground;
            int id=floorAt(i,k,j,ground);
            if(!id||(need&&id!=need)||max(ground,y.h)+160>=ceiling(i,j,ground))return false;
            h=first?B(ground):h.join(ground);first=false;
        }
        return !first;
    }
    bool finish(){
        if(x.l< -6385-halfWidth||x.h> -6385+halfWidth||
           z.l<5770-halfWidth||z.h>5770+halfWidth||!low(y.l)||!low(y.h))return false;
        int k=0;
        for(int i=0;i<=15;i++){
            if(!k&&y.l>=-4370&&y.h<=-4150)k=i;
            if((!k||i<=k+2)&&y.h+160>=-4140)return false;
            B h=0;
            if(!probe(60,50,65536,true)||!probe(30,24,65536,true)||!floors(h)||y.l<=h.h)return false;
            if(i<10)y=y+(20-2*i);
        }
        return k&&k+12<=15&&y.l>=-4325&&y.h<=-4115;
    }
};
bool bound(M m,middle::Fit p,bool project,Position* beforeZ=nullptr){
    Position box={{m.x-1/64.f,m.x+1/64.f},m.y,{m.z-1/32.f,m.z+1/32.f}};
    B h=0;
    if(!box.probe(60,50,65536,true)||!box.probe(30,24,65536,true)||
       !box.floors(h,1033)||h.l!=m.y||h.h!=m.y)return false;
    int diff=0;
    auto v=slide303(m,project?nearest(groundDir,stored,landingCamera,diff):groundDir,1);
    int floor=1033;
    for(int next:{1029,1029,1028,1653}){
        box.x=box.x+ts[floor].y*(v.vx*.25f);
        box.z=box.z+ts[floor].y*(v.vz*.25f);
        if(!box.probe(30,24,65536,true)||!box.probe(60,50,65536,true)||!box.floors(h,next))return false;
        if(next==1653){if(box.y.l<=h.h+100)return false;}
        else{
            if(box.y.h>h.l+100)return false;
            box.y=h;
        }
        floor=next;
    }
    auto program=p.dirs();
    float speed=v.s,vy=0;
    int yaw=v.yaw;
    bool bounced=false,freefall=false;
    for(int i=1;i<=58;i++){
        if(!box.body()||!box.floors(h))return false;
        if(i!=35&&box.y.l<=h.h)return false;
        int d=bounced?(freefall?32768:p.post):program[i];
        if(project)d=nearest(d,yaw,flight::ref[i-1].camera,diff);
        if(!freefall&&i>30){
            B gap=box.y-h;
            if(gap.l>500)freefall=true;
            else if(gap.h>500)return false;
        }
        speed-=.35f;speed+=1.5f*cs(d);speed-=1.f;
        if(!freefall)yaw=s16(int(yaw+512.f*sn(d)));
        float side=freefall?10*sn(d):0;
        float dx=.25f*(speed*sn(yaw)+side*sn(yaw+16384));
        float dz=.25f*(speed*cs(yaw)+side*cs(yaw+16384));
        bool landed=false;
        for(int q=1;q<=4;q++){
            box.x=box.x+dx;box.z=box.z+dz;box.y=box.y+vy*.25f;
            if(!box.probe(150,50,yaw)||!box.probe(30,50,yaw)||!box.floors(h))return false;
            if(box.y.l<=h.h){
                if(i!=34||bounced||freefall||vy>=0||box.y.h>h.l||!box.floors(h,1585))return false;
                box.y=h;landed=bounced=true;break;
            }
        }
        if((i>=34&&!bounced)||(i<58&&box.z.h>=5653))return false;
        vy=max(-75.f,vy-4.f);
        if(landed)vy*=-.5f;
    }
    if(beforeZ)*beforeZ=box;
    return freefall&&box.finish();
}
}
