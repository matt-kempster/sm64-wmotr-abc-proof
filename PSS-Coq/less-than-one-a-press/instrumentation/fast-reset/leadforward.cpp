// Forward checks of supported, aligned high-speed slide entries.
// Conditional starts. No input history to the start point is assumed.
// Build with C++17 -O3 -ffp-contract=off -fopenmp and include the decomp
// headers. Run in corner-study with no arguments for the 1597 example.
// With airlead-wide.log aircone-wide.log 8, run the finite seed survey.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Require assertions and ordinary binary32."
#endif
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
#include "first_slide.h"
struct Bin {int id,j,n,lo,hi;};
struct Group {
    int id,j,n,x,xx,z,zz;
    float y,yy;
    vector<pair<int,int>> yaw;
    int matched=0;
};
vector<Group> groups;
// Vary two full-magnitude steering directions from the one supplied
// entry. Keep the current heading and speed within the earlier necessary
// bounds for reaching the target after 32 subsequent air movements.
void variations(Air start){
    int total=0,cost=0,stopped[11]{},ok=0;
    for(int split=1;split<10;split++)
    for(int d=0;d<65536;d+=128)
    for(int e=0;e<65536;e+=128){
        Air m=start;total++;
        bool pass=true;
        for(int i=1;i<=10;i++){
            int result=m.test(i<=split?d:e);
            if(result!=1){stopped[i]++;pass=false;break;}
            int k=32-i,b=m.m.a>0?m.m.a-65536:m.m.a;
            int delta=max({0,b+23721,-23728-b});
            float s=m.m.s;
            if(delta>513*k||s<292.614f+max(-.16f*k,-1.16f*k+delta/256.f)
                ||s>292.616f+min(2.86f*k,3.092f*k-7.f*delta/4096.f)){
                cost++;pass=false;break;
            }
        }
        if(pass&&!ok++){
            printf("first +10 split %d dir %d then %d",split,d,e);
            m.m.print();puts("");
        }
    }
    printf("plans %d fail budget %d survive %d stopped by update",total,cost,ok);
    for(int i=1;i<=10;i++)printf(" %d",stopped[i]);
    puts("");
    assert(total==cost+ok+accumulate(stopped,stopped+11,0));
}
// A stronger test for 1597. Invert a pair of air directions, then
// verify exact target speed and yaw in free space after the rebound.
// This last part deliberately does not certify position, floor or timer.
bool terminal(){
    constexpr int target=-23728;
    constexpr float speed=292.61474609375f;
    for(int d=11008;d<=22016;d+=16)
    for(int e=d-256;e<=d+256;e+=16)
    for(int count=1;count<32;count++){
        auto dir=[&](int i){return i<count?d:e;};
        int a=target;float s=speed;
        for(int i=31;i>=0;i--){
            float turn=512.f*sn(dir(i));
            int u=s16(a-int(turn));
            if(s16(int(u+turn))!=a)u=s16(u-1);
            if(s16(int(u+turn))!=a)u=s16(u+2);
            if(s16(int(u+turn))!=a){a=-1;break;}
            a=u;s=(s+1.f-1.5f*cs(dir(i)))+.35f;
        }
        if(a<26400||a>26950)continue;
        Entry p{};assert(startPoint(1597,4868.5,5743.5,p));
        for(int yaw=(a+448)&~15;yaw<=a+576;yaw+=16){
            p.input.a=yaw;p.input.s=s+2.95f;
            for(int k=0;k<4;k++){
                auto v=slide303(p.input,0,1);
                if(v.yaw!=a+512)break;
                p.input.s+=s-(v.s-.35f-1);
            }
            auto v=slide303(p.input,0,1);Contacts c;Exit out;
            if(v.yaw!=a+512||!roll(p,v,c,out))continue;
            Air m{out.end};
            if(m.test(-16384)!=2||m.m.f!=1597||m.m.y< -299.165466309f||m.m.y> -284.806152344f)continue;
            if(m.m.x<5016||m.m.x>=5279||m.m.z<5424||m.m.z>=5630)continue;
            int b=m.m.a;float t=m.m.s,h=m.m.y;
            for(int i=0;i<32;i++){
                b=s16(int(b+512.f*sn(dir(i))));
                t-=.35f;t+=1.5f*cs(dir(i));t-=1.f;
                for(int q=0;q<4;q++)h+=max(-75.f,2.f-4*i)*.25f;
            }
            if(b!=target||t!=speed||h< -1919.0660400390625f||h> -1904.8060302734375f)continue;
            auto bits=[](float f){uint32_t u;memcpy(&u,&f,4);return u;};
            printf("ground vector %u %u, preceding xyz %u %u %u, takeoff xz %u %u, rebound xyz %u %u %u, speed %u, final y %u\n",
              bits(v.vx),bits(v.vz),bits(out.preX),bits(out.preY),bits(out.preZ),bits(out.end.x),bits(out.end.z),
              bits(m.m.x),bits(m.m.y),bits(m.m.z),bits(m.m.s),bits(h));
            printf("1597 j1 n32 start");p.input.print();
            printf(" q%d pre %.9g %.9g %.9g takeoff",out.q,out.preX,out.preY,out.preZ);
            out.end.print();printf(" air -16384 rebound");m.m.print();
            printf(" walls %s\n",c.list(true).c_str());
            printf("free space %d x %d then %d x %d: yaw %d speed %.9g height %.9g\n",count,d,32-count,e,b,t,h);
            variations(m);
            bool stopped=false;
            for(int i=0;i<32;i++) {
                int result=m.test(dir(i));
                if(result!=1){printf("calculator continuation stopped at +%d result %d",i+1,result);stopped=true;break;}
            }
            if(!stopped)printf("calculator continuation after +32");
            m.m.print();puts("");
            return true;
        }
    }
    return false;
}
int main(int argc,char** argv){
    init();indexCeilings();
    if(argc==1)return terminal()?0:1;
    assert(argc==4);
    ifstream F(argv[1]); string line;
    while(getline(F,line)){
        Group g;
        if(sscanf(line.c_str(),"cell %d %d %d %d %d %d %d %f %f",&g.j,&g.n,&g.id,&g.x,&g.xx,&g.z,&g.zz,&g.y,&g.yy)==9)groups.push_back(g);
    }
    ifstream B(argv[2]);
    while(getline(B,line)){
        Bin b;
        if(sscanf(line.c_str(),"bin %d %d %d %d %d",&b.id,&b.j,&b.lo,&b.hi,&b.n)==5)
        for(auto &g:groups)if(g.id==b.id&&g.j==b.j&&g.n==b.n)g.yaw.push_back({b.lo,b.hi});
    }
    groups.erase(remove_if(groups.begin(),groups.end(),[](const Group&g){return g.yaw.empty();}),groups.end());
    assert(groups.size()==19);
    vector<Entry> seeds;
    const int spacing=atoi(argv[3]);
    assert(spacing>0);
    for(auto &t:ts){
        if(!live(t.id)||t.y<=.01||t.high< -839||t.low> -216)continue;
        int x0=8191,z0=8191,x1=-8192,z1=-8192;
        for(auto v:t.v){ x0=min(x0,v.x);z0=min(z0,v.z);x1=max(x1,v.x);z1=max(z1,v.z); }
        for(int x=max(1000,x0);x<=x1;x+=spacing)
        for(int z=max(4500,z0);z<=z1;z+=spacing){
            Entry e{};
            if(startPoint(t.id,x+.5f,z+.5f,e)&&e.input.y>=-839&&e.input.y<=-216)seeds.push_back(e);
        }
    }
    long long rolls=0,lifts=0,air=0,first=0,inbox=0;
    #pragma omp parallel for schedule(dynamic,64) num_threads(6) reduction(+:rolls,lifts,air,first,inbox)
    for(int i=0;i<(int)seeds.size();i++){
        Entry e=seeds[i];
        for(int a=-42240;a<=-21504;a+=256)
        for(int s:{300,332,368,389}){
            e.input.s=s;e.input.a=s16(a);
            auto mv=slide303(e.input,0,1.f);Contacts c;Exit p;
            rolls++;
            if(!roll(e,mv,c,p))continue;
            lifts++;
            if(p.end.y< -727||p.end.y> -260)continue;
            air++;
            for(int dir:{0,16384,-16384}){
                Air m{p.end};
                for(int j=1;j<=4;j++){
                    int r=m.test(dir);
                    if(r==1)continue;
                    if(r!=2)break;
                    first++;
                    for(auto&g:groups)if(m.m.f==g.id&&j==g.j&&m.m.y>=g.y&&m.m.y<=g.yy&&m.m.x>=g.x&&m.m.x<g.xx+1&&m.m.z>=g.z&&m.m.z<g.zz+1){
                        inbox++;
                        int u=s16(m.m.a+23725)-23725;
                        if(none_of(g.yaw.begin(),g.yaw.end(),[&](auto b){return u>=b.first&&u<=b.second;}))continue;
                        float h=m.m.y;
                        for(int k=0;k<g.n;k++)for(int q=0;q<4;q++)h+=max(-75.f,2.f*j-4*k)*.25f;
                        if(h< -1919.165771484375f||h> -1904.8060302734375f)continue;
                        int d=max(0,abs(u+23725)-4);
                        if(m.m.s<292.614746f-.16f*g.n||m.m.s>292.614746f+2.86f*g.n)continue;
                        if(m.m.s<292.614746f-1.16f*g.n+d/256.f||m.m.s>292.614746f+3.092f*g.n-7*d/4096.f)continue;
                        #pragma omp critical
                        {
                            if(!g.matched++){
                                printf("group %d j%d n%d begin",g.id,j,g.n);e.input.print();
                                printf(" q%d flight",p.q);p.end.print();printf(" dir %d rebound",dir);m.m.print();
                                printf(" walls %s\n",c.list(true).c_str());fflush(stdout);
                            }
                        }
                    }
                    break;
                }
            }
        }
    }
    printf("seeds %zu rolls %lld lifts %lld air %lld first %lld inbox %lld\n",seeds.size(),rolls,lifts,air,first,inbox);
    for(auto &g:groups)printf("%d j%d n%d count %d\n",g.id,g.j,g.n,g.matched);
}
