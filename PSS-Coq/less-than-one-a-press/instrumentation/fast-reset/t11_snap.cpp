// Explore the last update before an ordinary first rebound on the
// straight road. A road support before the impact constrains the snap.
#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace snap {
using namespace pillar;
// Numerical allowance for the air calculations. Count *possible*
// contacts, not just whichever contact survives at a sample point.
void rounding(){
    int largest=0;
    for(int i=0;i<dim;i++)for(int j=0;j<dim;j++){
        auto& ws=grid[i+dim*j].w;
        if(ws.empty())continue;
        int x=i*128-8192,z=j*128-8192;
        // Even an entire 116-unit budget in this cell leaves room
        // before the larger ULP at |coordinate| = 8192.
        assert(x-1>=-8074&&x+129<=8074&&z-1>=-8074&&z+129<=8074);
        for(int l=x;l<x+128;l+=32)for(int m=z;m<z+128;m+=32)
        for(int k=-4700;k<=-2150;k+=64){
            Region a{{float(l-1),float(l+33)},{float(k),float(k+64)},{float(m-1),float(m+33)}};
            int n=0;
            for(auto t:ws)n+=contact(a,t,50)!=never;
            largest=max(largest,n);
        }
    }
    // No nonzero corrections after the rebound. The remaining air
    // updates still contribute four position additions each.
    double err=39*10*largest*.00035+65*4*.0007+65*.0001;
    printf("at most %d contacts per probe, positional allowance %.5f\n",largest,err);
    assert(err<2);
}
void body(){
    set<int> ids;
    int left=0,right=-9000,top=9000;
    for(int x=-7290;x<=-5435;x++)for(int z=-2190;z<=3460;z++)
    for(auto t:grid[box(x,z)].f){
        if(!t->contains(x,z))continue;
        float h=t->floor(x,z);
        if(h>=-4044||h< -5100)continue;
        ids.insert(t->id);
        left=min(left,x);right=max(right,x);top=min(top,z);
    }
    printf("live body X columns [%d,%d], Z >= %d, floors",left,right,top);
    for(int id:ids)printf(" %d",id);
    puts("");
    assert(left==-6869&&right==-5845&&top>=-1672);
}
void walls(int z,bool axial){
    Region a{{-6987,-5728},{-4600,-3894},{float(z),3577}};
    set<int> ids;
    for(float k=a.y.l;k<=a.y.h;k+=16)for(float l=a.z.l;l<=a.z.h;l+=16){
        Region v{a.x,{k,k+16},{l,l+16}};
        lists(v,[&](auto& walls){for(auto t:walls)if(contact(v,t,50)!=never)ids.insert(t->id);});
    }
    printf("Z >= %d walls",z);
    for(auto id:ids){
        auto t=ts[id];
        printf(" %d",id);fflush(stdout);
        assert(t.z<=.028f);
        if(axial)assert(t.z==0&&abs(t.x)==1&&(t.x==1?t.o==6869:t.o==-5845));
    }
    puts("");
}
constexpr int first=-1673,last=3460;
struct Floor{float lo=10000,hi=-10000;} line[last-first+1];
void floors(){
    for(int z=first;z<=last;z++){
        auto& row=line[z-first];
        for(int x=-6869;x<=-5845;x++){
            float h,h2;
            int k=floorAt(x,-4044,z,h);
            assert(k&&h<=-4043);
            // At each column, earlier floors enter the floor list
            // monotonically. Passing at both ends fixes the support.
            assert(k==floorAt(x,h-26,z,h2)&&h==h2);
            row.lo=min(row.lo,h);
            row.hi=max(row.hi,h);
        }
    }
    float gain=0,rise=0;
    for(int z=first;z<=last;z++)for(int j=max(first,z-71);j<=min(last,z+71);j++){
        gain=max(gain,line[j-first].hi-line[z-first].lo);
        if(j>=z)rise=max(rise,line[j-first].hi-line[z-first].lo);
    }
    printf("maximum road rise in 71 columns %.8f, positive Z %.8f\n",gain,rise);
    assert(gain<6.8f&&rise<.01f);
}
bool held(Region a,int r){
    bool ok=true;
    lists(a,[&](auto& list){
        bool seen=false;
        for(auto t:list)if(contact(a,t,r)==always){
            assert(t->z==0&&abs(t->x)==1);
            seen=true;
        }
        ok&=seen;
    });
    return ok;
}
void paired(){
    int bands=0;
    for(int z=first;z<=last;z++){
        B col={max(float(first),float(z-1)),min(float(last),float(z+1))};
        for(float y=line[z-first].lo-26;y<=-4044;y+=4){
            B feet={y,min(y+4,-4044.f)};
            for(bool west:{false,true}){
                float x=west?-6869:-5845;
                B body=west?B(x-1,x+24):B(x-24,x),air={x-50,x+50};
                assert(held({body,feet+60,col},50)||held({body,feet+30,col},24));
                assert(held({air,feet+150,col},50)||held({air,feet+30,col},50));
            }
            bands++;
        }
    }
    printf("Both walls protected in %d paired height/column boxes\n",bands);
}
// Minimum feasible Z component of the rebound velocity. Maximize
// positive progress toward the box for all remaining 26 movements.
void windows(){
    for(int d=-2048;d<=2048;d++){
        assert(cs(16*d)==cs(16*abs(d)));
        if(d>0)assert(cs(16*d)<=cs(16*(d-1)));
    }
    assert(271.75+65*.16<283);
    for(int upper=-1600;upper<=3100;upper+=100){
        double c=1;
        int need=5653-upper; // upper is a real Z bound, not a column
        for(int d=0;d<=2048;d++){
            double z=0;
            for(int i=1;i<=26;i++)
                z+=283.*max(0.f,cs(16*max(0,d-i*33)))+10.01;
            if(z>=need)c=min(c,double(cs(16*d)));
        }
        double s=need/26.-10.01-.16*26;
        assert(s>0&&(upper>0||c>0));
        int advance=c<=0?-71:int(floor(s*c/4-.01));
        float rise=-1000;
        for(int j=first;j<=min(last,upper);j++)
            for(int z=max(first,j-71);z<=min(last,j-advance+(upper>0&&advance>=0));z++)
                rise=max(rise,line[j-first].hi-line[z-first].lo);
        assert(rise>-1000);
        printf("Z <= %5d min cosine %+.5f advance >= %3d snap <= %.3f\n",
            upper,c,advance,ceil((18.75+rise)*1000)/1000);
    }
}
}
int main(){
    init();snap::rounding();snap::body();snap::walls(-1791,false);snap::walls(-1678,true);
    snap::floors();snap::paired();snap::windows();
}
