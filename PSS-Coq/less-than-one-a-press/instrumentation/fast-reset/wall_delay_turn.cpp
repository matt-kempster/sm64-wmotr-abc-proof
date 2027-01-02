// Screen raw air sticks on the 4075 recharge and C-up turn candidates.
// See wall_delay_turn.py for uninterrupted JP controller verification.
// This is a filter, with the rear turn and camera conditional on the branch.
#include "../late-1042/search/motion.h"
using Stick=pair<int,int>;
struct Aim {
    int yaw;
    float mag;
    Aim(int x,int y) {
        auto axis=[](int v){return float(v<=-8?v+6:v>=8?v-6:0);};
        float a=axis(x),b=axis(y);
        float r=sqrtf(a*a+b*b);
        if(r>64){a*=64/r;b*=64/r;r=64;}
        yaw=angle(-b,a);
        mag=(r/64)*(r/64);
    }
};
struct Trace {
    bool pair=false;
    int previous=0;
    void step(int,float,float,float,int,float,float){previous=0;}
    void touch(int q,float r,int w,float,float,float){
        if(q&&r==50&&previous==903&&(w==1034||w==1038)) pair=true;
        previous=q&&r==50?w:0;
    }
};
struct Row{
    double rank;
    int a,b,c,d,n;
    M m;
    string tag;
    int heading;
    bool operator<(const Row& r)const{
        return tie(tag,rank,a,b,c,d,n)<tie(r.tag,r.rank,r.a,r.b,r.c,r.d,r.n);
    }
};
// Additional necessary bounds for the verified 4205 second quarter.
// No supplied state is run. Inputs are measured endpoints plus control limits.
void geometry(){
    float x=1056.602294921875f, y=-2364.778076171875f,z=-5642.07373046875f;
    float grade=ts[1510].y;
    auto dist=[](int id,float x,float z){
        auto &t=ts[id];return t.x*x+t.z*z+t.o;
    };
    auto quarter=[&](float h,float v){return h+grade*(v*.25f);};
    float speed=272.94287109375f,vx=speed*sn(-12126),vz=speed*cs(-12126);
    x=quarter(x,vx);z=quarter(z,vz);
    assert(floorAt(x,y,z,y)==1510);
    assert(x==995.0010986328125f&&z==-5615.443359375f&&y==-2368.881103515625f);
    float x2=quarter(x,vx),z2=quarter(z,vz);
    assert(x2==933.39990234375f&&z2==-5588.81298828125f);
    cout<<setprecision(12)<<"q1 "<<x<<" "<<y<<" "<<z<<" q2 "<<x2<<" "<<z2
        <<" distances "<<dist(903,x2,z2)<<" "<<dist(1034,x2,z2)<<"\n";
    // X must reach 919, and the corrected exit with X >= 919
    // requires Z > -5600.42041015625 by T11Sharp. On a positive
    // westward/downhill heading, both improve monotonically with speed,
    // while the signed distance to 1034 decreases. Negative Z motions
    // cannot satisfy that Z threshold. Positive X cannot reach 919.
    float best=513;int bestA=0,lo=0,hi=-16384;
    for(int a=-16384;a<0;a+=16){
        auto at=[&](float s){return pair{quarter(x,s*sn(a)),quarter(z,s*cs(a))};};
        auto ok=[&](float s){
            auto [u,v]=at(s);
            return u<=919&&v> -5600.42041015625f&&dist(903,u,v)>=-50;
        };
        if(!ok(512)) continue;
        float l=0,h=512;
        while(nextafterf(l,h)<h){
            float m=(l+h)*.5f;
            if(ok(m))h=m;else l=m;
        }
        auto [u,v]=at(h);
        if(a==(-12126&~15))cout<<"reached X at "<<h<<" d1034 "<<dist(1034,u,v)<<"\n";
        if(dist(1034,u,v)<-50)continue;
        if(h<best){best=h;bestA=a;}
        lo=min(lo,a);hi=max(hi,a+15);
    }
    cout<<"necessary speed "<<best<<" yaw bin "<<bestA<<" outer hull "<<lo<<" "<<hi<<"\n";
    // 4206, already in freefall with vy=0. Evaluate the four ordinary
    // freefall wall/floor queries, assuming no ceiling or other interruption.
    // A lower-only push with positive velocity dot product fails ledge grab.
    int only=0;
    float minX=1e4,maxX=-1e4,minZ=1e4,maxZ=-1e4;
    for(int sx=-128;sx<=127;sx++)for(int sy=-128;sy<=127;sy++){
        float u=x2,v=z2;
        assert(!wall(u,y+60,v,50,0)&&!wall(u,y+30,v,24,0));
        Aim pad(sx,sy);
        int a=-12126,dir=s16(pad.yaw-23792-a);
        float f=(speed-.35f)+pad.mag*cs(dir)*1.5f-1;
        float side=pad.mag*sn(dir)*10;
        float dx=f*sn(a)+side*sn(a+16384),dz=f*cs(a)+side*cs(a+16384);
        bool good=true;
        for(int q=1;q<=4;q++){
            u+=dx*.25f;v+=dz*.25f;
            float rawX=u,rawZ=v,h;
            auto upper=wall(u,y+150,v,50,q),lower=wall(u,y+30,v,50,q);
            if(upper||lower!=(q==1?903:0)||floorAt(u,y,v,h)!=1653)good=false;
            if(lower&&(u-rawX)*dx+(v-rawZ)*dz<=0)good=false;
        }
        only+=good;
        minX=min(minX,u);maxX=max(maxX,u);minZ=min(minZ,v);maxZ=max(maxZ,v);
    }
    cout<<"all stick tests "<<only<<"/65536, X "<<minX<<" "<<maxX<<" Z "<<minZ<<" "<<maxZ<<"\n";
}
int main(int argc,char **argv){
    init();
    if(argc>1&&string(argv[1])=="--geometry"){geometry();return 0;}
    // All constants here are measured along the wall-assisted return from
    // course entry. The full Wafel run checks them anew before using a hit.
    const float before=-384.99798583984375f; // 4093, camera 2048
    const int cam=argc>1?stoi(argv[1]):-3141;
    map<float,Stick> land;
    map<int,Stick> turn;
    for(int x=-128;x<=127;x++)for(int y=-128;y<=127;y++){
        Aim v(x,y);
        int a=s16(v.yaw+2048+32768);
        float s=((before+.35f)+v.mag*cs(a)*1.5f)+2;
        land.emplace(s,Stick{x,y});
        int delta=s16(cam+v.yaw+6144);
        if(v.mag)turn.emplace(-6144+clamp(delta,-2048,2048),Stick{x,y});
    }
    vector<pair<float,Stick>> speeds(land.begin(),land.end());
    vector<Row> rows;
    long long count=0;
    #pragma omp parallel for schedule(dynamic,20) reduction(+:count)
    for(size_t i=0;i<speeds.size();i++){
        auto [s,pad]=speeds[i];auto [a,b]=pad;
        // If three neutral landing movements and eight full walking turns
        // reach corner 737 / 735 at step 4105, the X component is pinned
        // until 4113. The subsequent three turns pin Z against wall 698.
        float x=-7536;
        for(int n=4098;n<=4116;n++){
            s+=1.1f;
            if(n>=4114){
                float dx=s*sn(-2048*(n-4113))*.25f;
                for(int j=0;j<4;j++)x+=dx;
            }
        }
        if(pad==Stick{13,-15})assert(x==-7125.12890625f);
        vector<Row> local;
        for(auto [heading,stick]:turn){
            auto [c,d]=stick;
            M m{x,-4587,4168,(s+1.1f)-1,heading,1790};
            // Same displacement code on the last walk. Disregard the
            // deceleration wall result on 4117 and keep walking facing.
            frame(m);m.a=heading;m.s=s+1.1f;
            if(m.z<4060 || m.z>4300)continue;
            count++;
            for(int n=4118;n<=4230 && abs(m.s)>=264;n++){
                Trace t;
                int w=frame(m,t);
                auto add=[&](string label,double rank){
                    local.push_back({rank,a,b,c,d,n,m,label,heading});
                };
                if(t.pair)add("pair", -m.s);
                if(m.x>100 && m.z<-4700){
                    double dist=hypot(double(m.x)-919,double(m.z)+5600);
                    double low=hypot(double(m.x)-680.34,double(m.z)+5775.43);
                    if(dist<60)add("near",dist);
                    if(dist<150&&m.s>0){
                        double miss=abs(int(s16(m.a+14224)));
                        add("angle",dist+.025*miss+2*max(0.f,306-m.s));
                        if(w==-1)add("exit",dist+.025*miss+2*max(0.f,306-m.s));
                        if(m.s>=306)add("fast",dist+.025*miss);
                    }
                    if(low<80)add("low",low);
                    if(w==-1 && m.s>=268&&low<350)
                        add("lowair",low+.025*abs(int(s16(m.a+13864))));
                }
                if(w<0)break;
            }
        }
        if(!local.empty()){
            #pragma omp critical
            rows.insert(rows.end(),local.begin(),local.end());
        }
    }
    cout<<"camera "<<cam<<" distinct speeds "<<speeds.size()<<" headings "<<turn.size()<<" trajectories "<<count<<"\n";
    sort(rows.begin(),rows.end());map<string,int> hits;
    cout<<setprecision(10);
    for(auto r:rows){
        if(++hits[r.tag]>40)continue;
        cout<<r.tag<<" "<<r.rank<<" "<<r.a<<" "<<r.b<<" "<<r.c<<" "<<r.d<<" "<<r.heading<<" "<<r.n<<" "<<r.m.x<<" "<<r.m.y<<" "<<r.m.z<<" "<<r.m.s<<" "<<r.m.a<<" "<<r.m.f<<"\n";
    }
    for(auto [tag,n]:hits)cout<<"count "<<tag<<" "<<n<<"\n";
}
