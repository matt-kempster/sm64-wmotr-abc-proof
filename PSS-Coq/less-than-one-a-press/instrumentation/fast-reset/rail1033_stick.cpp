// Steering when joining the T11 route directly at the second landing.
// Use the static tables in build/t11-static. No emulator, camera update or
// assumption that a given camera/slide yaw or landing can be reached.
// Build like t11_controls.cpp in docs/twin-replay.md. The existing
// exhaustive magnitude check there isolates the full-strength bin below.
// Run without arguments for the survey or pass camera and stored yaw.
#define T11_CUBOIDS_LIBRARY
#include "t11_cuboids.cpp"
using namespace twinbox;

namespace rail1033 {
constexpr int target=2752;  // Full-strength direction of the recorded movement.
struct Choice { Pad pad{}; int count=0; };
array<Choice,65536> byPhase; // camera yaw minus prior stored slide yaw

void indexPads(){
    int full=0;
    set<int> angles;
    for(int x=-128;x<=127;x++)for(int y=-128;y<=127;y++){
        Pad pad{x,y};
        auto c=stick(pad,0,0);
        if(c.m!=1.f)continue;
        full++;
        angles.insert(c.d);
        for(int i=0;i<16;i++){
            auto &choice=byPhase[uint16_t(target+i-c.d)];
            auto cost=[](Pad p){return abs(p.first-raw[5].first)+abs(p.second-raw[5].second);};
            if(!choice.count++||cost(pad)<cost(choice.pad))choice.pad=pad;
        }
    }
    assert(full==49495&&angles.size()==7784);
    assert(byPhase[uint16_t(camera[5]+14480)].count==22);
}

// Moving the target direction by 16 changes the sine/cosine bin by one.
pair<Pad,int> nearestBin(int phase){
    for(int n=0;n<=2048;n++)for(int offset:{-n,n}){
        auto &c=byPhase[uint16_t(phase-16*offset)];
        if(c.count)return {c.pad,offset};
    }
    abort();
}

M check(int cam,int stored,Pad pad,int offset,M start=land2){
    auto c=stick(pad,cam,stored);
    assert(c.m==1.f&&uint16_t(c.d&~15)==uint16_t(target+16*offset));
    Motion motion=slide303(start,c.d,c.m);
    if(!offset)assert(sameMotion(motion,fromGround(5,0)));
    // Includes the two body probes, floor and ceiling checks, and the
    // ordinary four ground quarters with no intervening wall contact.
    M result{};
    bool left=slide(start,stored,pad,cam,result,false);
    assert(left&&result.f==1653);
    if(!offset&&same(start,land2))assert(same(result,depart2));
    return result;
}

void query(int cam,int stored){
    int phase=uint16_t(cam-stored);
    auto [pad,offset]=nearestBin(phase);
    M m=check(cam,stored,pad,offset);
    printf("camera %d stored %d exact pads %d chosen (%d,%d) bin delta %+d exit",
           cam,stored,byPhase[phase].count,pad.first,pad.second,offset);
    m.print(stdout);puts("");
}

// At full strength the stick can affect this motion only through its
// sine/cosine bin. Check one representative per selected bin at each of
// the cuboid's binary32 positions. Compare against the recorded input
// from the SAME position, which need not lead to the exact reference.
void cuboid(const map<int,pair<int,Pad>>& bins){
    int count=0,turn=0;
    float dxz=0,dy=0,ds=0;
    auto b=extents[5];
    for(int i=b.x0;i<=b.x1;i++)for(int j=b.z0;j<=b.z1;j++){
        M p=here(5,i,j,0);
        M ref=check(camera[5],-14480,raw[5],0,p);
        for(auto [off,ex]:bins){
            M m=check(ex.first,-14480,ex.second,off,p);
            if(!off)assert(same(m,ref));
            dxz=max(dxz,hypotf(m.x-ref.x,m.z-ref.z));
            dy=max(dy,abs(m.y-ref.y));
            ds=max(ds,abs(m.s-ref.s));
            turn=max(turn,abs(int(m.a)-ref.a));
        }
        count++;
    }
    assert(count==202606&&bins.size()==11);
    assert(dxz<.108f&&dy==0&&ds<.014f&&turn==0);
    printf("%d positions x %zu bins. Largest differences XZ %.9f, Y %.9f, speed %.9f, facing %d\n",
           count,bins.size(),dxz,dy,ds,turn);
}

void survey(){
    set<int> yaws;
    for(int a:gArctanTable)for(int j=0;j<4;j++)
        for(int sign:{-1,1})yaws.insert(s16(j*16384+sign*a));
    assert(yaws.size()==8192);
    // Holding the incoming horizontal vector fixed, the sixteen facings
    // in this bin all reconstruct it and converge to the same exit yaw.
    for(int a=-13872;a<=-13857;a++){
        M p=land2;p.a=a;
        assert(sn(a)==sn(land2.a)&&cs(a)==cs(land2.a));
        assert(same(check(camera[5],-14480,raw[5],0,p),depart2));
    }
    int exact=0,worst=0,turn=0;
    float dxz=0,dy=0,ds=0;
    map<int,pair<int,Pad>> bins;
    for(int phase=0;phase<65536;phase++){
        auto [pad,offset]=nearestBin(phase);
        M m=check(s16(phase-14480),-14480,pad,offset);
        bins.emplace(offset,make_pair(s16(phase-14480),pad));
        exact+=offset==0;
        worst=max(worst,abs(offset));
        turn=max(turn,abs(int(m.a)-depart2.a));
        dxz=max(dxz,hypotf(m.x-depart2.x,m.z-depart2.z));
        dy=max(dy,abs(m.y-depart2.y));
        ds=max(ds,abs(m.s-depart2.s));
    }
    assert(exact==63464&&worst==5);
    printf("Exact launch %d/65536 offsets. All leave on Q4 within %d bins.\n",exact,worst);
    printf("Largest selected exit differences XZ %.9f, Y %.9f, speed %.9f, facing %d\n",dxz,dy,ds,turn);
    cuboid(bins);
    for(int cam:{8991,camera[5]}){
        int matches=0;
        for(int stored:yaws){
            auto &c=byPhase[uint16_t(cam-stored)];
            if(!c.count)continue;
            check(cam,stored,c.pad,0);
            matches++;
        }
        printf("At camera %d, %d/%zu arctangent yaws reproduce the launch\n",cam,matches,yaws.size());
        assert(matches==(cam==8991?7900:7928));
    }
    for(int stored:{-14480,-14225,-14216,-13867,-13858}){
        assert(yaws.count(stored));
        query(camera[5],stored);
    }
}
} // namespace rail1033

int main(int argc,char **argv){
    init();indexCeilings();rail1033::indexPads();
    if(argc==1)rail1033::survey();
    else if(argc==3)rail1033::query(s16(stoi(argv[1])),s16(stoi(argv[2])));
    else{cerr<<"usage: rail1033_stick [camera_yaw stored_slide_yaw]\n";return 2;}
}
