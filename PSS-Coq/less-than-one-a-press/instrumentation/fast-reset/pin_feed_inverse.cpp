// Work backwards from the desired Rory landing. Keep ALL possible wall
// predecessors in each box. A residual box is not a controller path.
#define PIN_TURN_GEOMETRY_LIBRARY
#include "pin_turn_geometry.cpp"

struct Goal{ Step p; I speed,side; int lo,hi; bool aligned=false; };
const Goal primary{{{1489,1512},{-1965,-1940},{-2788,-2765}},
                   {290.5f,291.5f},{9.5f,10},-23600,-23569};
I travel(bool X,Goal t,int prev,int turn){
    I vel(1e6,-1e6),s=t.speed+I(-.16f*prev,2.86f*prev);
    auto trig=X?sn:cs;
    for(int a=(t.lo-turn)&~15;a<=t.hi+turn;a+=16){
        I v=s*trig(a)+(prev&&!t.aligned?I(-10,10):t.side)*trig(a+16384);
        vel=hull(vel,v);
    }
    return vel*.25f+I(-.002f,.002f);
}
// The preceding quarter comes from an actual on-map location. Reverse
// map boundaries with margin for truncation and the wall corrections.
bool shrink(Step &p){
    p.x={max(p.x.l,-8193.f),min(p.x.h,8193.f)};
    p.z={max(p.z.l,-8193.f),min(p.z.h,8193.f)};
    return p.x.l<=p.x.h && p.z.l<=p.z.h;
}
bool undo(Step &p,float up,float radius){
    Step want=p;
    for(auto &b:blocks){
        float margin=1+101*b.walls->size();
        if(want.x.l>b.x.h+margin||want.x.h<b.x.l-margin||
           want.z.l>b.z.h+margin||want.z.h<b.z.l-margin) continue;
        boxes({b.x,want.y+up,b.z},radius,*b.walls,want,p);
    }
    return shrink(p);
}
// All at-risk body polls over the road are too close to support to
// transfer. Check the static cell selection at each integer coordinate.
void road(){
    // PinFeed.road_query tolerates one unit after multiplying the
    // vertical discrepancy by 1333. Check the local float heights.
    double err=0;
    for(int z=-2810;z<=-1800;z++){
        double h=ts[1220].floor(1456,z);
        err=max(err,fabs(1333*(h+1812)-133*(z+1477)));
    }
    assert(err<=1);
    printf("maximum scaled road height error %.9f\n",err);
    for(int x=1456;x<=2275;x++)for(int z=-2810;z<=-1800;z++){
        float h=ts[1220].floor(x,z),found;
        int f=floorAt(x,h-77,z,found);
        assert((f==1220||f==1541)&&found==h);
    }
}
bool closeRoad(Step p){
    return p.x.l>=1456&&p.x.h<=2275&&p.z.l>=-2810&&p.z.h<=-1800&&
      p.y.l>=ts[1220].floor(1456,int(p.z.h))-76&&p.y.h< -1500;
}
// A final quarter at vy >= -16 would have to travel downhill
// faster than the road descends. Check nominal previous Y as well as
// the absence of an extra position correction at the last poll.
void approach(Goal t){
    Step q=t.p, a=q;
    auto unchanged=[&](){
        assert(a.x.l==q.x.l&&a.x.h==q.x.h&&a.z.l==q.z.l&&a.z.h==q.z.h);
    };
    undo(q,30,50);undo(q,150,50);unchanged();
    auto dz=travel(false,t,0,0);
    q.x=q.x-travel(true,t,0,0);q.z=q.z-dz;
    q.y=q.y+I(-10,19);
    a=q;undo(q,30,24);undo(q,60,50);unchanged();
    assert(q.x.l>=1456&&q.x.h<=2275&&q.z.l>=-2810&&q.z.h<=-1800);
    float minDrop=100;
    for(int z=int(t.p.z.l);z<=int(t.p.z.h);z++){
        float h=ts[1220].floor(1456,z);
        // For a negative truncated integer z, real Z is in (z-1,z].
        int prior=int(z-1-dz.h);
        minDrop=min(minDrop,ts[1220].floor(1456,prior)-h);
    }
    printf("previous");q.show();printf(" min floor drop %.8f\n",minDrop);
    assert(minDrop>4.01f);
    if(t.aligned){
        assert(ts[1220].floor(1456,int(q.z.l))>=-1939);
        assert(ts[1220].floor(1456,int(t.p.z.h))<=t.p.y.h);
    }
}

// i=0 ordinary. i=1..18 is the bounce poll. i=19 is any capped
// rebound, i=20 is an airborne butt slide transferring without a bounce.
bool inspect(Goal t,int i,int n,int phase,int guaranteed=0){
    float lift=i==20?0.f:min(37.5f,2.f*i);
    int elapsed=i==20?0:i;
    Step p=t.p;
    int forced=guaranteed;
    float last=max(-75.f,lift-4*n);
    if(t.aligned){
        p.y.l=-1939+last*.25f-.01f;
        p.y.h=t.p.y.h;
        if(p.y.l>p.y.h)return true;
    }
    for(int k=0;k<=4*n+phase;k++){
        // At n=66, the entire suffix to prev=36 uses -75 and
        // all timer guards are enabled. Any larger n has the same
        // suffix. Fail the calculation if that suffix does not suffice.
        if(n==66&&k==4*37+phase){
            fprintf(stderr,"terminal suffix exceeded for i%d phase%d\n",i,phase);
            abort();
        }
        if(k>=phase&&(k-phase)%4==0){
            int prev=(k-phase)/4;
            // If the switch cannot occur here and it had to occur on
            // or before this poll, it had to be strictly earlier.
            if(i&&!t.aligned&&prev==forced&&closeRoad(p)){
                forced++;
                if(forced>n||(i!=19&&forced>n+elapsed-30))return true;
            }
            if(i&&n-prev+elapsed>=30){
                Step clip=p;clip.y=clip.y+I(-501,81);
                if(supports(clip,false).empty()){
                    if(t.aligned)return true;
                    forced=max(forced,prev);
                }
            }
            if(!undo(p,30,24)||!undo(p,60,50))return true;
        }
        if(k==4*n+phase)break;
        if(!undo(p,30,50)||!undo(p,150,50))return true;
        int prev=k<phase?0:1+(k-phase)/4;
        // The last movement before switching uses the same yaw as
        // the first freefall movement. Only earlier ones can turn.
        int turn=t.aligned?prev*512:i?max(0,prev-1-forced)*512:0;
        p.x=p.x-travel(true,t,prev,turn);
        p.z=p.z-travel(false,t,prev,turn);
        p.y=p.y-max(-75.f,lift-4*(n-prev))*.25f+I(-.002f,.002f);
    }
    if(i&&!t.aligned&&forced>guaranteed)return inspect(t,i,n,phase,forced);
    if(!lift){
        if(!undo(p,60,50)||!undo(p,30,24))return true;
        p.x=p.x+I(-130,130);p.z=p.z+I(-130,130);
    }
    p.y=p.y+I(-1,1);
    auto live=supports(p,lift>0);
    if(!live.empty()){
        #pragma omp critical
        {
            printf("i%d n%d q%d",i,n,phase);p.show();
            for(auto f:live)printf(" %d",f);
            puts("");
        }
    }
    return live.empty();
}
#ifndef PIN_FEED_INVERSE_LIBRARY
int main(int argc,char**argv){
    setup();road();
    Goal t=primary;
    if(argc>1&&string(argv[1])=="aligned")
        t={{{1494,1494},{-1965,-1942.60f},{-2786,-2786}},{291.265625f,291.265625f},0,-23216,-23216,true};
    else if(argc>1&&string(argv[1])=="wide")
        t={{{1489,1512},{-1965,-1940},{-2788,-2765}},{290.5f,292.f},0,-23248,-23201,true};
    else if(argc>1&&string(argv[1])=="extended")
        t={{{1489,1512},{-1965,-1940},{-2788,-2765}},{288.390625f,291.5f},{9.5f,10.f},-23600,-23505};
    else if(argc>1)return 1;
    approach(t);
    int counts[21]={},blocked[21]={};
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(int i=t.aligned?1:0;i<=(t.aligned?19:20);i++){
        float b=i==20?0.f:min(37.5f,2.f*i);
        for(int n=0;n<=66;n++){
            if(!t.aligned&&i&&i!=19&&n+(i==20?0:i)<30)continue;
            if(b-4*n> -16)continue;
            for(int q=1;q<=4;q++){
                int times=n==66?100:1;
                counts[i]+=times;
                blocked[i]+=times*inspect(t,i,n,q);
            }
        }
    }
    for(int i=0;i<=20;i++)printf("i%d %d excluded of %d\n",i,blocked[i],counts[i]);
}
#endif
