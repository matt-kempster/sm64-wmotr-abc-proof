// Outward enclosures from archived arch starts, allowing missed
// contacts while testing each possible first landing or bounce. No velocity assignment to a controller history.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
namespace archair {
I nothing(){return I(1e6f,-1e6f);}
struct State{
    Step p{nothing(),nothing(),nothing()};
    I a=nothing(),v=nothing();
    int rows=0;
    void add(float x,float y,float z,int angle,float speed){
        ++rows;
        p.x=hull(p.x,x); p.y=hull(p.y,y); p.z=hull(p.z,z);
        a=hull(a,float(angle));v=hull(v,speed);
    }
};
void load(const char* file,map<pair<int,int>,State>& starts){
    ifstream in(file);assert(in);
    int i,u,w,a,f;float x,y,z,v,vy;
    while(in>>i>>u>>w>>x>>y>>z>>v>>a>>f>>vy){
        assert(vy==0);
        if(v<250)continue;
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        starts[{a/512,int(z/64)}].add(x,y,z,a,v);
    }
}
void move(Step& p,float y,float r){
    Step old=p;
    float bound=nextafterf(8192,0);
    p.x=I(max(-bound,p.x.l),min(bound,p.x.h));
    p.z=I(max(-bound,p.z.l),min(bound,p.z.h));
    if(p.x.l>p.x.h||p.z.l>p.z.h){
        p=old;
        return;
    }
    if(max(p.x.w(),p.z.w())<256)refinedWall(p,y,r);
    else pushBox(p,y,r);
    if(old.x.l< -bound||old.x.h>bound||old.z.l< -bound||old.z.h>bound){
        p.x=hull(p.x,old.x);p.z=hull(p.z,old.z);
    }
}
// Split heading at the end of each block of movements. Between blocks
// intersect the forward and backward turning cones, retaining heading.
void branch(int id,State s,int start){
    int stop=min(start+6,24);
    int lim=513*(stop-start);
    for(int left=int(s.a.l)-lim;left<=int(s.a.h)+lim;left+=1536){
        int right=min(left+1535,int(s.a.h)+lim);
        Step p=s.p;
        bool ok=true;
        for(int j=start+1;j<=stop&&ok;++j){
            if(j>1){move(p,60,50);move(p,30,24);}
            I speed(s.v.l-j*2.86f,s.v.h+j*.16f),dx=nothing(),dz=nothing();
            int lo=max(int(s.a.l)-513*(j-start),left-513*(stop-j));
            int hi=min(int(s.a.h)+513*(j-start),right+513*(stop-j));
            for(int a=lo&~15;a<=hi;a+=16){
                dx=hull(dx,speed*sn(a));dz=hull(dz,speed*cs(a));
            }
            for(int q=1;q<=4;++q){
                p.y=p.y+max(-18.75f,1.f-j);
                p.x=p.x+dx*.25f;p.z=p.z+dz*.25f;
                move(p,150,50);move(p,30,50);
                // Ordinary air quarters stay on the static map.
                p.x=I(max(-8192.f,p.x.l),min(8192.f,p.x.h));
                p.z=I(max(-8192.f,p.z.l),min(8192.f,p.z.h));
                if(p.x.l>p.x.h||p.z.l>p.z.h){ok=false;break;}
                printf("%d,%d,%d,%d,%d,%d",id,s.rows,j,q,lo,hi);
                for(auto i:{p.x,p.y,p.z})printf(",%.17g,%.17g",double(i.l),double(i.h));
                puts("");
            }
        }
        if(ok&&stop<24){
            auto t=s;t.p=p;t.a=I(left,right);
            branch(id,t,stop);
        }
        }
    }
    }
    int main(int argc,char**argv){
        setup();
        map<pair<int,int>,archair::State> starts;
        assert(argc==3);
        archair::load(argv[1],starts);
        archair::load(argv[2],starts);
        puts("group,rows,j,q,lo,hi,x_lo,x_hi,y_lo,y_hi,z_lo,z_hi");
        int i=0;
        for(auto &item:starts)archair::branch(++i,item.second,0);
}
