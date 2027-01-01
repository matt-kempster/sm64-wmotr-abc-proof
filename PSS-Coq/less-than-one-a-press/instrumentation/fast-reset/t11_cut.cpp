// Check the original corner cut and the later successful continuation.
// Both tests use relative directions only.
#define T11_BEND_LIBRARY
#include "t11_bend.cpp"
void check(bool success){
    using namespace bend;
    constexpr float incoming=269.94f;
    constexpr int g=4816;
    constexpr int original[]={
        0,1218,1383,1585,1832,2133,2499,3071,3480,4122,4883,5716,6821,
        7771,8955,10060,11100,12548,12849,13537,14046,14580,13685,-10646,
        -9424,10392,10834,11280,11738,12198,12006,11789,11554,11299,11009,
        10931,10680,10315,9921,9463,8955,8368,7703,6941,6230,5437,4609,
        3703,2754,1673,899,33,-44,-64,-76,-70,-25,117,485,2385
    };
    constexpr int improved[]={
        0,1218,1383,1585,1832,2133,2499,3071,3480,4122,4883,5716,6821,
        7771,8955,10060,11100,12548,12849,13537,14046,14580,13685,-8665,
        -8029,8105,9354,12232,11969,11316,11475,11507,11536,11218,11229,
        11253,11085,11278,9571,9519,8333,8067,6854,7328,5998,5191,4286,
        3294,3209,3123,3121,2097,-1196,1792,436,-1398,2279,1029,1877,2257
    };
    static_assert(size(original)==60&&size(improved)==60);
    auto& d=success?improved:original;
    auto m=middle::cell(incoming);
    m.x-=1/64.f;m.z+=1/32.f;
    printf("landing turn %d",g);m.print();puts("");
    Run r{};
    assert(exitAt(m,slide303(m,g,1),r.m));
    printf("launch");r.m.print();puts("");
    Costs cost{};cost.detail=true;
    float gap=1e9;
    int closest=0;
    double atRebound=0;
    for(int i=1;i<=59;i++){
        if(i==22){
            const auto& a=r.m;
            assert(a.x> -4588&&a.x< -4570&&a.z> -3262&&a.z< -3251&&cost.total==0);
            int yaw=s16(int(a.a+512.f*sn(d[i])));
            float v=a.s-.35f;v+=1.5f*cs(d[i]);v-=1.f;
            float x=a.x+.25f*(v*sn(yaw)),z=a.z+.25f*(v*cs(yaw));
            double D=266*(x+4588.)-154*(z+3251.);
            printf("q85 X %.9f Z %.9f yaw %d speed %.9f D %.9f\n",x,z,yaw,v,D);
            assert(z> -3201&&D< -50*hypot(266.,154.));
        }
        assert(r.step(i,d[i],cost));
        if(i==22)assert(cost.total==0);
        if(i==34){
            assert(r.b==34&&r.quarter==1&&r.bounce.f==1417);
            atRebound=cost.total;
        }
        if(i>34)assert(cost.total==atRebound);
        if(i==21||i==28||i==34||i==50||i==51||i==59){
            printf("move %d",i);r.m.print();puts("");
        }
        if(i>=34&&i<=50){
            float h=0;
            int f=floorAt(r.m.x,r.m.y,r.m.z,h);
            assert(f&&live(f));
            float left=500.f-(r.m.y-h);
            if(left<gap){gap=left;closest=i;}
            if(i==50){
                int first=0;
                for(int z=3380;z<=3450;++z){
                    auto& a=r.m;
                    float ground=0;
                    int id=floorAt(a.x,a.y,z,ground);
                    assert(id==778||id==782);
                    if(a.y-ground>500.f){
                        if(!first)first=z;
                    }else assert(!first);
                }
                assert(first);
                printf("at fixed X and Y, first Z in 3380..3450 above the trigger %d, delta %.9f\n",
                       first,first-r.m.z);
            }
        }
    }
    auto& a=r.m;
    double dist=hypot(a.x+6385.,a.z-5770.);
    printf("after %d gap to 500 %.9f total correction %.9f\n",closest,gap,cost.total);
    printf("distance %.9f freefall %d hit %d\n",dist,r.ff,hit(r,true));
    fflush(stdout);
    assert(closest==50&&cost.total<116&&dist<117&&low(a.y));
    if(success)assert(gap<0&&r.ff==51&&live(r.atFreefall)&&hit(r,true));
    else assert(gap>0&&!r.ff&&!hit(r,true));
}
int main(int argc,char**argv){
    assert(argc==2);
    init();indexCeilings();flight::read(argv[1]);flight::regression();
    check(false);check(true);
}
