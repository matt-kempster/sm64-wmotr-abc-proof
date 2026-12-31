// For a fixed movement, which camera headings still have a raw stick that
// reproduces its next velocity?  See docs/twin-replay.md. Do not use fast-math.
#define T11_CUBOIDS_LIBRARY
#include "t11_cuboids.cpp"
using namespace twinbox;
int radius2(Pad p){
   int x=adj(p.first),y=adj(p.second);
   return min(4096,x*x+y*y);
}
int facing(int i){return i==2?-14216:i==5?-14480:centersT11[i].a;}
bool fits(int i,int lane,int d,float m){
    auto a=here(i,0,0,lane);
    if(i==2||i==5){
       static const Motion known[]={fromGround(2,-1),fromGround(2,0),fromGround(5,0)};
       return sameMotion(slide303(a,d,m),known[i==5?2:lane+1]);
    }
    a.s-=.35f;
    a.s+=1.5f*cs(d)*m;
    a.s-=1.f;
    a.a=s16(int(a.a+512.f*sn(d)*m));
    auto b=centersT11[i+1];
    return a.s==b.s&&a.a==b.a;
}

int main(int argc,char**argv){
    if(argc!=2){cerr<<"usage: t11_controls OUTPUT_DIRECTORY\n";return 2;}
    init();
    ofstream control(string(argv[1])+"/t11-controls.csv");
    ofstream pads(string(argv[1])+"/t11-sticks.csv");
    assert(control&&pads);
    control<<"stage,reference,adjusted_square,direction,angles,phases,raw_matches\n";
    pads<<"adjusted_square,offset,x,y\n";
    map<int,float> mag;
    map<int,map<int,Pad>> byAngle;
    map<int,map<int,int>> counts;
    for(int x=-128;x<=127;x++)for(int y=-128;y<=127;y++){
        Pad p{x,y};
        int k=radius2(p);
        auto c=stick(p,0,0);
        auto q=mag.emplace(k,c.m);
        assert(q.first->second==c.m);
        counts[k][c.d]++;
        auto r=byAngle[k].emplace(c.d,p);
        auto cost=[](Pad a){return a.first*a.first+a.second*a.second;};
        if(cost(p)<cost(r.first->second))r.first->second=p;
    }
    assert(mag.size()==1168);
    for(int i=2;i<=5;i++){
        int d0=-1,k0=-1;
        // One adjustment for lower-speed landing and one for reference.
        for(int lane=(i==2?-1:0);lane<=0;lane++){
            int count=0;
            for(auto [k,m]:mag)for(int d=0;d<65536;d+=16){
                if(!fits(i,lane,d,m))continue;
                count++;
                if(k0<0){k0=k;d0=d;}
                assert(k0==k&&d0==d);
            }
            assert(count==1);
        }
        auto c=stick(raw[i],camera[i],facing(i));
        assert(k0==radius2(raw[i])&&d0==uint16_t(c.d&~15));
        set<int> phases;
        int rawCount=0;
        for(auto [a,p]:byAngle[k0]){
            // The table uses 16 consecutive angles per direction.
            for(int j=0;j<16;j++){
                int diff=s16(d0+j-a);
                phases.insert(diff);
                auto u=stick(p,diff,0);
                assert(u.m==mag[k0]&&uint16_t(u.d&~15)==d0);
                assert(fits(i,0,u.d,u.m)&&(i!=2||fits(i,-1,u.d,u.m)));
                if(diff==s16(camera[i]-facing(i)))rawCount+=counts[k0][a];
            }
            if(i==2||i==3)pads<<k0<<","<<a<<","<<p.first<<","<<p.second<<"\n";
        }
        assert(phases.size()==(i==2?384:63464));
        assert(phases.count(s16(camera[i]-facing(i)))&&rawCount>0);
        if(i==2){
            assert(phases.count(s16(camera[i]+14225)));
            assert(!phases.count(s16(8991+14225)));
        }
        control<<stages[i]<<","<<facing(i)<<","<<k0<<","<<d0<<","<<byAngle[k0].size()
               <<","<<phases.size()<<","<<rawCount<<"\n";
        cout<<stages[i]<<" angles "<<byAngle[k0].size()<<" phases "<<phases.size()
            <<" raw sticks at recorded camera "<<rawCount<<"\n";
    }
    control.close();pads.close();assert(control&&pads);
}
