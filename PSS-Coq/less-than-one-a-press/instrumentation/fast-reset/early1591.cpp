// Search the first flight after a supplied age-one rebound on floor 1591.
// Relative directions are ideal full-strength sticks, not controller samples.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
Air start() {
    Air a{{5231.28564f,-222.570633f,5069.52881f,308.23938f,29869,1591}};
    a.t=a.bounce=1;a.vy=2;
    return a;
}
struct Trial{
    Air a;
    array<int,36> dirs{};
    int transfer=0;
    float rank=0;
};
// Same quarter tests as Air::test, allowing freefall sideways control.
int fall(Trial &b,int d){
    auto &a=b.a;
    auto &[x,y,z,s,facing,f]=a.m;
    if(b.transfer!=a.t){
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        float h;if(!floorAt(x,y,z,h))return -1;
    }
    s-=.35f;s+=1.5f*cs(d);s-=1.f;
    float side=10.f*sn(d);
    float dx=.25f*(s*sn(facing)+side*sn(facing+16384));
    float dz=.25f*(s*cs(facing)+side*cs(facing+16384));
    for(int q=1;q<=(a.t==35?2:4);q++) {
        x+=dx;z+=dz;y+=.25f*a.vy;
        int u=wall(x,y+150,z,50,q),l=wall(x,y+30,z,50,q);
        float h;f=floorAt(x,y,z,h);
        if(!f||max(y,h)+160.f>=ceiling(x,z,h))return -2;
        if(a.t==35&&q==2)return y<=h?2:1;
        if(y<=h)return -3;
        int w=u?u:l;
        if(w&&abs(int(s16(ts[w].ang-facing)))>24576)return -4;
    }
    a.vy=max(-75.f,a.vy-4.f);
    return 1;
}
int advance(Trial &b,int d){
    int t=b.a.t+1;
    b.dirs[t]=d;
    if(!b.transfer){
        int r=b.a.test(d);
        if(r!=3)return r;
        b.transfer=t;
    }else ++b.a.t;
    return fall(b,d);
}
int main(int argc,char **argv){
    init();indexCeilings();
    int bin=argc>1?atoi(argv[1]):1024;
    assert(bin>=16&&16384%bin==0);
    // Exhaust all ideal directions on the first poll.
    int first=65536,last=-65536,landings=0,success=0;
    for(int d=-32768;d<32768;d+=16){
        Air a=start();
        int r=a.test(d);
        if(r==1){success++;first=min(first,d);last=max(last,d);}
        if(r==-3)landings++;
    }
    printf("First poll 4096 bins, %d airborne from %d through %d, %d landings.\n",success,first,last,landings);
    vector<Trial> frontier{{start()}};
    for(int t=2;t<=35&&!frontier.empty();t++){
        unordered_map<uint64_t,Trial> cells;
        float xl=9999,xh=-9999,zl=9999,zh=-9999;
        int al=65536,ah=0;long count[6]={},pass=0;
        float minGap=1e6;Trial best;long switched=0,landed=0,hits=0;
        for(const auto &a:frontier)for(int d=-16384;d<=16384;d+=bin){
            Trial b=a;int r=advance(b,d);
            auto m=b.a.m;
            if(r<0)count[-r]++;
            if(r<0)continue;
            if(t==35&&(!b.transfer||10.f*sn(d)<9.5f||m.s>291.5f))continue;
            int yaw=uint16_t(m.a);
            int turns=b.transfer?0:34-t;
            float target=max({0,41936-yaw,yaw-42031})/513.f;
            if(target>turns)continue;
            float potential=m.s-1.35f*turns+1.5f*sqrtf(max(0.f,turns*turns-target*target))+
                .155f*(35-t-turns)+.005f*turns;
            if(potential<288.390625f)continue;
            pass++;
            switched+=!!b.transfer;
            landed+=r==2;
            hits+=r==2&&m.f==1541&&m.x>=1489&&m.x<=1512&&m.z>=-2788&&m.z<=-2765;
            xl=min(xl,m.x);xh=max(xh,m.x);zl=min(zl,m.z);zh=max(zh,m.z);
            al=min(al,yaw);ah=max(ah,yaw);
            float gap=hypotf(m.x-1500,m.z+2776);
            if(gap<minGap){minGap=gap;best=b;}
            auto key=(uint64_t(int(m.x+8192)/22)<<36)|(uint64_t(int(m.z+8192)/22)<<20)|(uint64_t(yaw/96)<<8)|!!b.transfer;
            b.rank=potential;
            auto it=cells.find(key);
            if(it==cells.end()||b.rank>it->second.rank)cells[key]=b;
        }
        frontier.clear();
        for(auto &c:cells)frontier.push_back(c.second);
        if(frontier.size()>12000){
            nth_element(frontier.begin(),frontier.begin()+12000,frontier.end(),[](auto &a,auto &b){return a.rank>b.rank;});
            frontier.resize(12000);
        }
        printf("t%d kept%zu pass%ld land%ld bonk%ld x%.1f..%.1f z%.1f..%.1f a%d..%d",t,frontier.size(),pass,count[3],count[4],xl,xh,zl,zh,al,ah);
        if(pass){printf(" nearby %.2f",minGap);best.a.m.print();}
        printf(" fall%ld q2land%ld hit%ld\n",switched,landed,hits);
        if(pass&&(t==32||t==35)){
            printf("  closest dirs");
            for(int i=2;i<=t;i++)printf(" %d",best.dirs[i]);
            printf(" switch%d\n",best.transfer);
        }
        fflush(stdout);
    }
}
