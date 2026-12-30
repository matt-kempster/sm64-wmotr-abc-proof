// A last support just west of the road's center must be an OUTPUT
// of a ground wall check, or of the two body checks before movement.
#define AIMLAUNCH_LIBRARY
#include "aimlaunch.cpp"
namespace before1584 {
using namespace launch1585;
bool possible(Step raw,Step want,bool body,int depth){
    Step p=raw;
    refinedWall(p,60,50);
    if(body)refinedWall(p,30,24);
    if(!p.x.meets(want.x)||!p.z.meets(want.z))return false;
    if(depth==0)return true;
    Step a=raw,b=raw;
    auto split=[](I& u,I& v){u.h=v.l=(u.l+u.h)*.5f;};
    if(raw.x.w()>=max(raw.z.w(),raw.y.w()))split(a.x,b.x);
    else if(raw.z.w()>=raw.y.w())split(a.z,b.z);
    else split(a.y,b.y);
    return possible(a,want,body,depth-1)||possible(b,want,body,depth-1);
}
bool poll(Step w,bool body,float pad){
    Step p=w;p.y=p.y+I(-pad,pad);
    if(body)alt::back(p,30,24);
    alt::back(p,60,50);
    return possible(p,w,body,24);
}
// If a supported previous quarter used the same ground vector, it
// started in this box before the two ground wall probes. Include
// every surface normal and the full permissible 100-unit step.
I prior(Step w){
    Step p=w;p.y=p.y+I(-100.01f,100.01f);
    alt::back(p,60,50);alt::back(p,30,24);
    p.x=p.x+I(-.01f,57.01f);p.z=p.z+I(-.01f,45.51f);
    I possible=late::empty;
    for(auto &t:ts)if(t.id&&t.y>.01){
        I x=lift::clip(p.x+I(-1,1),{float(min({t.v[0].x,t.v[1].x,t.v[2].x})),float(max({t.v[0].x,t.v[1].x,t.v[2].x}))});
        I z=lift::clip(p.z+I(-1,1),{float(min({t.v[0].z,t.v[1].z,t.v[2].z})),float(max({t.v[0].z,t.v[1].z,t.v[2].z}))});
        if(x.l>x.h||z.l>z.h)continue;
        I v=(x*t.x+z*t.z+t.o)*(-1);
        I y=lift::clip(p.y,I(v.l/t.y-.01f,v.h/t.y+.01f));
        if(y.l<=y.h)possible=hull(possible,y);
    }
    return possible;
}
void check(const char *path){
    setup();alt::indexBlocks();
    ifstream in(path);string line;
    assert(in&&getline(in,line));
    int n=0;
    puts("floor,x,z,body,ground20,ground40,ground100,selected,prior_y_low,prior_y_high");
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream s(line);
        int q,f,z,l,h,a;assert(s>>q>>f>>z>>l>>h>>a);
        if(f!=1584||!a)continue;
        assert(q==2);
        for(int x=l;x<=h;x++){
            Step w{span(x),ts[f].floor(x,z),span(z)};
            float y;int selected=floorAt(x,w.y.l,z,y);
            auto a=prior(w);
            assert(a.l<=a.h&&a.l>=w.y.l-20&&a.h<=w.y.l+20);
            // The floor selector truncates the height to an integer.
            // Check the entire enclosing interval, including both ends.
            for(int u=int(w.y.l-20);u<=int(w.y.l+20);u++)
                assert(floorAt(x,u,z,y)==selected);
            if(selected==f)assert(!poll(w,true,0)&&!poll(w,false,20));
            printf("%d,%d,%d,%d,%d,%d,%d,%d,%.9g,%.9g\n",f,x,z,poll(w,true,0),poll(w,false,20),poll(w,false,40),poll(w,false,100),selected,a.l,a.h);
            n++;
        }
    }
    assert(n==98);
    Step start{1470.f,ts[1220].floor(1470,-2787),-2787.5f};
    Step last{1479.87695f,ts[1541].floor(1479,-2786),-2786.24438f};
    assert(poll(start,true,0)&&poll(last,false,20));
}
}
int main(int argc,char **argv){assert(argc==2);before1584::check(argv[1]);}
