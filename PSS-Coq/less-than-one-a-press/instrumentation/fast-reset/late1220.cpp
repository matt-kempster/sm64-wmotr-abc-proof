#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use assertions and ordinary floating point."
#endif
// Outgoing flights from a supplied 1220 landing. Full stick, headings
// relative to stored slide yaw on the ground and to facing in the air.
#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
int main(int argc,char **argv){
    assert(argc==2||argc==3);
    struct Seed{float x,z,s;int a,d,u,j,v;};
    vector<Seed> seeds;
    if(argc==3){
        ifstream csv(argv[2]);string row;assert(csv&&getline(csv,row));
        while(getline(csv,row)){
            replace(row.begin(),row.end(),',',' ');
            istringstream ss(row); Seed v;int i,q;float y,f;
            assert(ss>>i>>v.x>>y>>v.z>>v.s>>v.a>>v.d>>q>>f>>v.u>>v.j>>v.v);
            seeds.push_back(v);
        }
        assert(seeds.size()==224);
    }
    setup(); indexCeilings();
    mt19937 rng(1220);
    int n=atoi(argv[1]),next=0,live30=0,bounced=0,after=0,valid=0,bad[49]={};
    int floors[2000]={};
    int goodSpeed=0;
    double best=-1e6;
    puts("trial,x,y,z,speed,yaw,ground_dir,exit_q,exit_speed,dir1,split,dir2,bounce_t,bounce_x,bounce_y,bounce_z,bounce_speed,bounce_yaw,max_late_moves,forward_Z_upper_no_push");
    auto pick=[&](int a,int b){return int(rng()%unsigned(b-a+1))+a;};
    for(int i=0;i<n;i++){
        Entry p{};
        float x=pick(1456,1607)+.25f,z=-pick(1529,1912)-.25f;
        Seed seed{};
        if(argc==3){
            seed=seeds[i%seeds.size()];
            x=clamp(seed.x+pick(-128,128)*.25f,1456.25f,1607.75f);
            z=clamp(seed.z+pick(-200,200)*.25f,-1912.75f,-1529.25f);
        }
        if(!startPoint(1220,x,z,p)||!p.airClear)continue;
        ++valid;
        int yaw=pick(-23632,-23201),d=pick(-2048,2047)*16;
        p.input.a=yaw;p.input.s=pick(288391,292000)/1000.f;
        if(argc==3){
            p.input.s=clamp(seed.s+pick(-1500,2500)/1000.f,288.390625f,292.f);
            p.input.a=clamp(seed.a+pick(-160,160),-23632,-23201);
            d=s16(seed.d+16*pick(-384,384));
        }
        Contacts c;Exit e{};
        if(!roll(p,slide303(p.input,d,1.f),c,e))continue;
        next++; Air r{e.end};
        int a=pick(-768,2047)*16,b=pick(390,1690)*16,k=pick(1,29);
        if(argc==3){
            a=s16(seed.u+16*pick(-192,192));
            b=s16(seed.v+16*pick(-160,160));
            k=clamp(seed.j+pick(-3,3),1,29);
        }
        int u=0;
        for(int j=1;j<=48;j++){
            u=r.test(j<=k?a:b);
            if(j==30&&u==1)live30++;
            if(u!=1)break;
        }
        if(r.t>30&&u==3)bad[r.t]++;
        if(r.t>31)after++;
        if(u==2){
            floors[r.m.f]++;
            if(r.m.f!=1585)continue;
            bounced++;
            goodSpeed+=e.end.s>=280;
            // Let every movement after the rebound point along +Z,
            // gain .16 speed and get ten units of sideways velocity.
            // Include .02 for coordinate rounding per movement. No
            // intervening collisions or height changes in this bound.
            assert(r.m.s>=135);
            float y=r.m.y,vy=r.vy;
            double Z=r.m.z;
            int moved=0;
            for(int k=1;k<=40;k++){
                for(int t=0;t<4;t++) y+=.25f*vy;
                vy=max(-75.f,vy-4);
                if(y< -4424)break;
                Z+=double(r.m.s)+.16*k+10.02;
                moved=k;
            }
            assert(y< -4424&&moved<34);
            best=max<double>(best,Z);
            printf("%d,%.9g,%.9g,%.9g,%.9g,%d,%d,%d,%.9g,%d,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%d,%d,%.3f\n",
                i,p.input.x,p.input.y,p.input.z,p.input.s,p.input.a,d,e.q,e.end.s,
                a,k,b,r.t,r.m.x,r.m.y,r.m.z,r.m.s,r.m.a,moved,ceil(Z*1000)/1000);
        }
    }
    fprintf(stderr,"at least 280 on departure %d max Z no push %.3f\n",goodSpeed,ceil(best*1000)/1000);
    fprintf(stderr,"tested %d starts %d launches %d live30 %d air32 %d bounce1585 %d\n",n,valid,next,live30,after,bounced);
    for(int i=31;i<=48;i++)if(bad[i])fprintf(stderr," freefall%d:%d",i,bad[i]);
    fputc(10,stderr);
    for(int i=0;i<2000;i++)if(floors[i])fprintf(stderr," %d:%d",i,floors[i]);
    fputc(10,stderr);
}
