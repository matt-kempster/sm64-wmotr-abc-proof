// Replay the first grounded movement after every late, fast landing.
// Keep both frame-start body queries, including shifts to another floor.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"
#include "latefirstbounds.h"
// Forward hull from this exact landing. Group adjacent directions and
// subdivide only if the enlarged interval permits separation from the road.
bool remainsGrounded(M m,int lo,int hi,int a,int b){
    auto [u,w]=bounds(m,I(a/128.f,b/128.f),lo,hi);
    Step pos{m.x,m.y,m.z};
    I ny(ts[m.f].y);
    for(int q=1;q<=4;q++){
        pos.x=pos.x+product(u*.25f,ny);
        pos.z=pos.z+product(w*.25f,ny);
        refinedWall(pos,30,24);refinedWall(pos,60,50);
        if(pos.x.w()>80||pos.z.w()>80)break;
        I H(1e6,-1e6),N=H;
        assert(pos.y.w()<400);
        for(int x=int(pos.x.l);x<=int(pos.x.h);x++)
        for(int z=int(pos.z.l);z<=int(pos.z.h);z++){
            // As integer query height increases, candidates can enter
            // but never leave the ordered list. Matching endpoints
            // suffice. Split the full integer range otherwise.
            float L,U;
            int f=floorAt(x,pos.y.l,z,L),g=floorAt(x,pos.y.h,z,U);
            if(f==g){
                if(f){H=hull(H,L);N=hull(N,ts[f].y);}
            }else{
                for(int y=int(pos.y.l);y<=int(pos.y.h);y++){
                    float h;int i=floorAt(x,y,z,h);
                    if(i){H=hull(H,h);N=hull(N,ts[i].y);}
                }
            }
        }
        // No floor halts ground movement. A low ceiling can likewise
        // halt it. Ignoring ceilings can only add ordinary successors.
        if(H.l>H.h)return true;
        if(pos.y.h>H.l+100.f)break;
        if(q==4)return true;
        pos.y=H;ny=N;
    }
    if(hi-lo>=32&&hi-lo>=256*(b-a)){
        int mid=((lo+hi)/2)&~15;
        return remainsGrounded(m,lo,mid,a,b)&&remainsGrounded(m,mid,hi,a,b);
    }
    if(b-a>=2){
        int mid=(a+b)/2;
        return remainsGrounded(m,lo,hi,a,mid)&&remainsGrounded(m,lo,hi,mid,b);
    }
    if(hi-lo>=32){
        int mid=((lo+hi)/2)&~15;
        return remainsGrounded(m,lo,mid,a,b)&&remainsGrounded(m,mid,hi,a,b);
    }
    return false;
}

int main(int argc,char **argv){
    init();indexCeilings();
    assert(argc==2);
    ifstream in(argv[1]);string line;
    assert(getline(in,line));int count=0;
    puts("row,landed,on_poll,x_shift,z_shift,launches,fast_launches,max_speed,ordinary_no_takeoff_bound,best_t11_yaw_gap,quarter,release_x,release_y,release_z,release_speed,release_yaw,release_floor,dir,magnitude");
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream s(line);
        M m;string skip;
        for(int j=0;j<19;j++)s>>skip;
        assert(s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f);
        Entry p{};p.x=m.x;p.z=m.z;
        wall(p.x,m.y+60,p.z,50,0,p.prior);wall(p.x,m.y+30,p.z,24,0,p.prior);
        float h;int f=floorAt(p.x,m.y,p.z,h);assert(f);
        p.input={p.x,m.y,p.z,m.s,m.a,f};
        int n=0,fast=0,delta=1e6,dir=0; float maxs=0,mag=0;
        Exit win{};
        for(float t:{0.f,.25f,.5f,.75f,1.f})
        for(int d=0;d<65536;d+=16){
            Exit e{};Contacts c{};
            auto v=slide303(p.input,d,t);
            if(!roll(p,v,c,e))continue;
            n++;maxs=max(maxs,e.end.s);
            if(e.end.s<288.390625f)continue;
            ++fast;
            int k=abs(int(s16(e.end.a+14216)));
            if(k<delta||(k==delta&&e.end.s>win.end.s)){
                delta=k;win=e;dir=d;mag=t;
            }
        }
        printf("%d,%d,%d,%.9g,%.9g,%d,%d,%.9g,",++count,m.f,f,p.x-m.x,p.z-m.z,n,fast,maxs);
        if(n)printf("skip,");else printf("%d,",int(remainsGrounded(p.input,0,65536,0,128)));
        if(fast)printf("%d,%d,%.9g,%.9g,%.9g,%.9g,%d,%d,%d,%.2f\n",delta,win.q,win.end.x,win.end.y,win.end.z,win.end.s,win.end.a,win.end.f,dir,mag);
        else puts(",,,,,,,,,");
    }
    assert(count==74);
}
