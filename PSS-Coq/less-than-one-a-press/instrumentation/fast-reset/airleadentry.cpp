// Earlier ground departure into the exact airborne-state predecessor cells.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main lift41_main
#include "lift41.cpp"
#undef main
#pragma GCC diagnostic pop
namespace entry {
struct Cell{int j,n,id,x,z;};
const Cell candidates[]={{1,32,1599,5371,5860},{2,31,1601,4573,5935},
 {3,29,1615,3104,6592},{4,28,1619,2720,5790},{4,29,1615,3073,6116}};
const float target=292.61474609375f;
const I nil(1e6,-1e6);
struct Summary{
 int counts[5]{};
 I yaw=nil,speed=nil;
 Step bounds{nil,nil,nil};
 float gap=-1e6;
};
// Recompute the outgoing direction bins for the same state before
// searching the earlier departure. See airleadcone.cpp.
// Group by the heading and speed on the rebound update. Keep all
// independent earlier directions allowed by the turn and speed limits.
int check(Cell c,int q,int lo,int hi,I s,Summary &r){
    auto [age,n,id,x,z]=c;
    float h=ts[id].floor(x,z);
    assert(ts[id].contains(x,z));
    Step p{{float(x),float(x+1)},I(h)+I(-79.05f,.02f),{float(z),float(z+1)}};
    if(!lift::floorCheck(p,lift::Snap,id,r.gap))return 0;
    for(int j=age;j>=1;j--){
        int k=age-j;
        I vx=nil,vz=nil,speed=s+I(-.16f*k,2.86f*k);
        for(int a=((lo-513*k)&~15);a<=hi+513*k;a+=16){
            vx=hull(vx,speed*sn(a));vz=hull(vz,speed*cs(a));
        }
        for(int i=0;i<(k?4:q);i++){
            if((k||i)&&!lift::floorCheck(p,lift::Fly,0,r.gap))return 1;
            pre(p,30,50);pre(p,150,50);
            p.x=p.x-vx*.25f+I(-.002f,.002f);p.z=p.z-vz*.25f+I(-.002f,.002f);
            p.y=lift::undoY(p.y,float(1-j));
        }
        pre(p,30,24);pre(p,60,50);
    }
    if(!lift::floorCheck(p,lift::Launch,0,r.gap))return 2;
    // Grant any ground direction. With speed <= 400, one quarter
    // of travel including rounding fits within 100 on each axis.
    Step first=p;
    pre(p,60,50);pre(p,30,24);
    p.x=p.x+I(-100,100);p.z=p.z+I(-100,100);p.y=p.y+I(-1,1);
    pre(p,30,24);pre(p,60,50);
    bool found=false;
    for(int f:supports(p,false)){
        auto&t=ts[f];
        for(int u=int(p.x.l);u<=int(p.x.h)&&!found;u++)
        for(int v=int(p.z.l);v<=int(p.z.h);v++)
            if(t.contains(u,v)&&p.y.meets(t.floor(u,v))){found=true;break;}
    }
    if(!found)return 3;
    r.yaw=hull(r.yaw,I(lo,hi));r.speed=hull(r.speed,s);
    r.bounds.x=hull(r.bounds.x,first.x);r.bounds.y=hull(r.bounds.y,first.y);
    r.bounds.z=hull(r.bounds.z,first.z);return 4;
}
void run(Cell c,int da,float ds, const vector<pair<int,int>>& angles){
    if(angles.empty())return;
    for(int q=1;q<=4;q++){
        Summary r;
        for(auto [low,high]:angles)
        for(int a=low;a<=high;a+=da)
        for(float v=target-.16f*c.n-.01f;v<=target+2.86f*c.n+.01f;v+=ds){
            I s(v,min(v+ds,target+2.86f*c.n+.01f));
            r.counts[check(c,q,a,min(high,a+da-1),s,r)]++;
        }
        printf("%d j%d q%d",c.id,c.j,q);
        for(int t:r.counts)printf(" %d",t);
        if(r.counts[4]){
            printf(" yaw %.0f %.0f speed %.3f %.3f",r.yaw.l,r.yaw.h,r.speed.l,r.speed.h);
            r.bounds.show();
        }
        printf(" gap %.3f\n",r.gap);fflush(stdout);
    }
}
}
int main(int argc,char**argv){
    setup();
    assert(argc==2);
    ifstream input(argv[1]);assert(input);
    map<pair<int,int>,vector<pair<int,int>>> bins;
    string line;int rows=0;
    while(getline(input,line)){
        int id,j,lo,hi,n;
        if(line.rfind("group ",0)==0)rows++;
        if(sscanf(line.c_str(),"bin %d %d %d %d %d",&id,&j,&lo,&hi,&n)==5)
            bins[{id,j}].emplace_back(lo,hi);
    }
    assert(rows==5&&bins.count({1601,2}));
    for(auto c:entry::candidates)entry::run(c,256,100,bins[{c.id,c.j}]);
    return 0;
}
