// Can an ordinary level launch supply a timer-one falling state?
// Invert all four quarters of its one completed air update and look for
// the last grounded support. Keep the raw relative bins unrestricted.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main old_main
#include "lowpoll.cpp"
#undef main
#pragma GCC diagnostic pop
float margin=1e6;
int prior(Step p, bool show=false){
    float x=p.x.l,y=p.y.l,z=p.z.l;
    const float v=320.110046f;
    int walls=0;
    for(int n=0;n<=4;n++){
        // At n=4 allow initial body pushes and the launch-quarter
        // ground wall tests. Else allow the two air passes.
        if(n==4)walls+=lowpoll::reaches(p,30,24)||lowpoll::reaches(p,60,50);
        else walls+=lowpoll::reaches(p,30,50)||lowpoll::reaches(p,150,50);
        if(n==4)break;
        p.x=p.x-v*sn(27200)*.25f+I(-.001f,.001f);
        p.z=p.z-v*cs(27200)*.25f+I(-.001f,.001f);
    }
    // Even with an arbitrary previous heading, a horizontal norm of
    // 410 allows less than 103 per coordinate in a ground quarter.
    float h=-1e6;int hit=0,drop=0,top=-1;
    for(int u=int(p.x.l);u<=int(p.x.h);u++)for(int w=int(p.z.l);w<=int(p.z.h);w++){
        float q;int f=floorAt(u,y,w,q);
        if(f&&y>q+100.f)drop++;
    }
    for(int u=int(p.x.l-103);u<=int(p.x.h+103);u++)
        for(int w=int(p.z.l-103);w<=int(p.z.h+103);w++)
            for(auto t:grid[box(u,w)].f)if(t->contains(u,w)){
                float q=t->floor(u,w);
                if(q>h){h=q;top=t->id;}
                if(q==y)hit++;
            }
    if(show)printf("X %.6f Z %.6f Y %.6f launch [%.6f,%.6f] [%.6f,%.6f] wall %d drop %d highest %.6f on %d equal %d\n",
        x,z,y,p.x.l,p.x.h,p.z.l,p.z.h,walls,drop,h,top,hit);
    margin=min(margin,y-h);
    return (walls?1:0)+(h>=y?2:0);
}
void region(bool near){
    margin=1e6;
    int counts[4]={};
    int x0=near?4868:4600,z0=near?5614:6100,L=near?130:200;
    for(int x=x0;x<x0+L;x+=10)for(int z=z0;z<z0+L;z+=10){
        I y(-230);
        int n=100;
        if(near){
            y=I(1e6,-1e6);
            n=0;
            for(int i=x;i<x+10;i++)for(int j=z;j<z+10;j++)if(ts[1597].contains(i,j)){
                y=hull(y,ts[1597].floor(i,j));n++;
            }
            if(!n)continue;
            y=y+I(1,50);
        }
        int k=prior({I(x,x+10),y,I(z,z+10)});
        counts[k]+=n;
    }
    printf("near %d cells excluded %d wall %d height %d both %d min gap %.6f\n",
        int(near),counts[0],counts[1],counts[2],counts[3],margin);
    assert(!counts[1]&&!counts[2]&&!counts[3]);
    assert(counts[0]==(near?9373:40000)&&margin>(near?17.64f:123.09f));
}
int main(){
    setup();indexCeilings();
    prior({4725.70508f,-230.f,6206.71631f},true);
    prior({4993.5f,-319.678314f,5648.5f},true);
    prior({4943.5f,-291.451447f,5708.5f},true);
    region(false);region(true);
}
