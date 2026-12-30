// Direct flight from the six supplied takeoffs in fresh14tight2.log.
// Full-strength ideal controller directions are relative to current yaw.
#define PSS_PIN_AIR_TAIL_LIBRARY
#include "pin_air_tail.cpp"
struct Start {int speed,yaw; M state;};
constexpr Start rows[]={
    {330, 32000,{5268.67725f,-210.667526f,4914.37793f,328.664307f,32026,1652}},
    {330, 32256,{5260.68555f,-210.966675f,4913.88770f,328.687042f,32290,1652}},
    {350,-32000,{5273.16406f,-210.659744f,4915.44531f,348.812103f,-31965,1652}},
    {350,-31744,{5264.69922f,-210.958893f,4916.17432f,348.839355f,-31712,1652}},
    {350,-31488,{5256.25391f,-211.397995f,4917.11035f,348.867310f,-31451,1652}},
    {350,-31232,{5247.83398f,-211.886948f,4918.25439f,348.895905f,-31201,1652}}
};
struct Trial{
    Air a;
    array<int,35> dirs{};
    int transfer=0;
    float rank=0;
};
// Follow the timer test and motion order in Air::test. Stop at first
// ground contact in either action, keeping the pre-snap position.
int advance(Trial &b,int d,int &q){
    Air &a=b.a;
    int t=++a.t;b.dirs[t]=d;
    auto &[x,y,z,s,facing,f]=a.m;
    wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
    float h;f=floorAt(x,y,z,h);
    if(!f)return -1;
    if(!b.transfer&&t>30&&y-h>500.f)b.transfer=t;
    s-=.35f;s+=1.5f*cs(d);s-=1.f;
    float side=0;
    if(b.transfer)side=10.f*sn(d);
    else facing=s16(int(facing+512.f*sn(d)));
    float dx=.25f*(s*sn(facing)+side*sn(facing+16384));
    float dz=.25f*(s*cs(facing)+side*cs(facing+16384));
    bool bonk=false;
    for(q=1;q<=(t==34?1:4);q++) {
        x+=dx;z+=dz;y+=.25f*a.vy;
        int u=wall(x,y+150,z,50,q),l=wall(x,y+30,z,50,q);
        f=floorAt(x,y,z,h);
        if(!f||max(y,h)+160.f>=ceiling(x,z,h))return -2;
        if(y<=h)return 2;
        int w=u?u:l;
        if(w&&abs(int(s16(ts[w].ang-facing)))>24576)bonk=true;
    }
    --q;
    a.vy=max(-75.f,a.vy-4.f);
    return bonk?-4:1;
}
#ifndef PSS_EARLY_DIRECT_LIBRARY
void search(Start row,int step,int cap,bool slide,bool steer){
    const int left=slide?42288:41936,right=slide?42335:42031;
    const float low=slide?290.5f:288.390625f,high=slide?292.f:291.5f;
    printf("start %d %d %s",row.speed,row.yaw,slide?"slide":"fall");row.state.print();puts("");
    int outcomes[7]={};
    for(int d=-32768;d<32768;d+=16){
        Air a{row.state};Trial b{a};int q=0;
        int r=a.test(d);
        outcomes[4+r]++;
        assert(r==1&&advance(b,d,q)==1&&q==4);
        assert(a.m.x==b.a.m.x&&a.m.z==b.a.m.z&&a.m.y==b.a.m.y&&a.m.s==b.a.m.s&&a.m.a==b.a.m.a);
    }
    printf("First poll: air %d bounce %d land %d bonk %d other %d\n",
        outcomes[5],outcomes[6],outcomes[1],outcomes[0],outcomes[2]+outcomes[3]);
    vector<Trial> frontier{{{row.state}}};
    for(int t=1;t<=34&&!frontier.empty();t++){
        unordered_map<uint64_t,Trial> cells;
        int lo=65536,hi=0,bonk=0,land=0,bounce=0,air=0,falls=0,aim=0,nearby=0,good=0,hit=0;
        float zl=9999,zh=-9999,minGap=1e6,anyGap=1e6;
        Trial best;
        for(const auto &a:frontier)for(int d=-32768;d<32768;d+=step){
            Trial b=a;int q=0,r=advance(b,d,q);
            auto m=b.a.m;
            if(r<0){bonk+=r==-4;continue;}
            if(r==2&&m.f==1541)good++;
            if((!b.transfer)==slide&&((t==33&&q==4)||(t==34&&q==1))){
                int yaw=uint16_t(m.a);
                bool vel=yaw>=left&&yaw<=right&&m.s>=low&&m.s<=high&&(slide||sn(d)*10.f>=9.5f);
                bool here=m.x>=1489&&m.x<=1512&&m.z>=-2788&&m.z<=-2765;
                aim+=vel;
                nearby+=here;
                hit+=vel&&here&&r==2&&m.f==1541;
                float gap=hypotf(m.x-1500,m.z+2776);
                anyGap=min(anyGap,gap);
                if(vel){
                    if(gap<minGap){minGap=gap;best=b;}
                    zl=min(zl,m.z);zh=max(zh,m.z);
                }
            }
            if(r==2){
                if(!b.transfer&&a.a.vy<4.f&&ts[m.f].y>=.9848077f)bounce++;else land++;
                continue;
            }
            air++;falls+=!!b.transfer;
            if(slide&&b.transfer)continue;
            int yaw=uint16_t(m.a);
            lo=min(lo,yaw);hi=max(hi,yaw);
            int spare=34-t;
            float needYaw=max({0,left-yaw,yaw-right})/513.f;
            if(needYaw>(b.transfer?0:max(0,spare-!slide)))continue;
            float offset=m.s-1.35f*spare;
            float needSpeed=max({0.f,low-offset,offset-high})/1.51f;
            float cost=hypotf(needSpeed,needYaw);
            if(cost>spare+.1f)continue;
            b.rank=spare-cost;
            if(steer){
                // Rank approximate travel along an arc to the requested
                // heading. This deliberately ignores future wall pushes.
                int end=(left+right)/2;
                float half=.5f*(end-yaw)*float(M_PI/32768.);
                float len=(spare-.9f)*.5f*(m.s+291)*(half?sinf(half)/half:1.f);
                b.rank-=hypotf(m.x+len*sn((yaw+end)/2)-1500,m.z+len*cs((yaw+end)/2)+2776)/90.f;
            }
            auto key=(uint64_t(int(m.x+8192)/22)<<36)|(uint64_t(int(m.z+8192)/22)<<20)|(uint64_t(yaw/96)<<8)|!!b.transfer;
            auto it=cells.find(key);
            if(it==cells.end()||b.rank>it->second.rank)cells[key]=b;
        }
        frontier.clear();
        for(auto &entry:cells)frontier.push_back(entry.second);
        if((int)frontier.size()>cap){
            nth_element(frontier.begin(),frontier.begin()+cap,frontier.end(),[](auto &a,auto &b){return a.rank>b.rank;});
            frontier.resize(cap);
        }
        printf("t%d kept%zu air%d land%d bounce%d bonk%d a%d..%d fall%d land1541=%d",t,frontier.size(),air,land,bounce,bonk,lo,hi,falls,good);
        if(t>=33)printf(" velocity%d inside%d hit%d any%.2f",aim,nearby,hit,anyGap);
        if(aim){printf(" z%.1f..%.1f nearest %.2f",zl,zh,minGap);best.a.m.print();printf(" switch%d",best.transfer);}
        puts("");
        if(aim){
            printf("directions %d %d %s t%d",row.speed,row.yaw,slide?"slide":"fall",t);
            for(int i=1;i<=t;i++)printf(" %d",best.dirs[i]);
            puts("");
        }
        fflush(stdout);
    }
}
int main(int argc,char **argv){
    init();indexCeilings();
    int step=argc>1?atoi(argv[1]):2048;
    int cap=argc>2?atoi(argv[2]):4000;
    bool steer=argc>3&&atoi(argv[3]);
    assert(step>=16&&16384%step==0&&cap>0);
    for(bool slide:{false,true})for(auto row:rows)search(row,step,cap,slide,steer);
}
#endif
