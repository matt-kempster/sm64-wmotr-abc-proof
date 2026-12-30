// Check all contact quarters from each proposed earlier rebound. Permit a
// remote departure. See lift41.cpp for the exact floor-query subintervals.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main lift41_main
#include "lift41.cpp"
#undef main
#pragma GCC diagnostic pop
// Start with the observed post-rebound velocity and undo the earlier
// quarters. Give the last grounded quarter 100 units in both axes plus
// wall pushes and the preceding frame poll. Do not require the recorded
// launch yaw, or even a particular direction from the grounded slide.
bool nearby(lift::Goal g,int q,Step p){
    float drop=-1e6f;
    if(!lift::floorCheck(p,lift::Snap,g.f,drop))return false;
    for(int j=g.age;j>=1;j--){
        int k=g.age-j;
        I vx(1e6,-1e6),vz(1e6,-1e6),s=I(g.s)+I(-.125f,.125f)+I(-.16f*k,2.86f*k);
        for(int a=(g.a-16-513*k)&~15;a<=g.a+16+513*k;a+=16){
            vx=hull(vx,s*sn(a));vz=hull(vz,s*cs(a));
        }
        for(int i=0;i<(k?4:q);i++){
            if((k||i)&&!lift::floorCheck(p,lift::Fly,0,drop))return false;
            pre(p,30,50);pre(p,150,50);
            p.x=p.x-vx*.25f+I(-.002f,.002f);
            p.z=p.z-vz*.25f+I(-.002f,.002f);
            p.y=lift::undoY(p.y,float(1-j));
        }
        pre(p,30,24);pre(p,60,50);
    }
    assert(lift::floorCheck(p,lift::Launch,0,drop));
    assert(g.s+.125f+2.86f*g.age<400);
    pre(p,60,50);pre(p,30,24);
    p.x=p.x+I(-100,100);p.z=p.z+I(-100,100);p.y=p.y+I(-1,1);
    pre(p,30,24);pre(p,60,50);
    for(int f:supports(p,false)){
        auto&t=ts[f];
        for(int u=int(p.x.l);u<=int(p.x.h);u++)
        for(int v=int(p.z.l);v<=int(p.z.h);v++)
            if(t.contains(u,v)&&p.y.meets(t.floor(u,v)))return true;
    }
    return false;
}
int main(int argc,char**argv){
    assert(argc==2);setup();
    ifstream in(argv[1]);assert(in);string line;
    map<pair<int,int>,lift::Result> totals;map<pair<int,int>,int> prior;int k,n;
    set<tuple<int,int,float,float,float,int>> unique;
    while(getline(in,line)){
        lift::Goal g;
        if(sscanf(line.c_str(),"result %d %d %d %d %f %f %f %f %d",&k,&g.age,&n,&g.f,&g.x,&g.y,&g.z,&g.s,&g.a)!=9)continue;
        if(!unique.emplace(g.f,g.age,g.x,g.z,g.s,g.a).second)continue;
        auto &r=totals[{g.f,g.age}];
        assert(ts[g.f].floor(g.x,g.z)==g.y);
        for(int q=1;q<=4;q++){
            Step p{I(g.x),I(g.y)+I(-79.05f,.02f),I(g.z)};
            float drop=-1e6f;
            auto out=lift::test(g,p,q,I(0),drop);
            r.n[out]++;r.drop=max(drop,r.drop);
            if(out==lift::Open&&nearby(g,q,p)){
                prior[{g.f,g.age}]++;
                printf("survivor %d %s\n",q,line.c_str());
            }
        }
    }
    for(auto& [k,r]:totals){printf("entry %d %d",k.first,k.second);r.print();printf(",%d\n",prior[k]);}
    printf("count %zu\n",unique.size());
}
