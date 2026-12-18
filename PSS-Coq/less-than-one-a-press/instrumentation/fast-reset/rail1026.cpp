// Supplied geometry only. The controller does not choose an arbitrary heading here.
#include "pair1198.h"
struct Probe:Pair {
    bool touched=false;
    void touch(int q,float r,int w,float x,float z,float y){
        Pair::touch(q,r,w,x,z,y);
        if(q && (w==1184 || w==1196))touched=true;
    }
};
bool turns(int wall,int a){
    int d=abs(int(s16(ts[wall].ang-a)));
    return d<0x2aaa || d>0x5555;
}
struct Stats {
    long total=0, direct=0, air=0, beforeTurn=0, touchedAir=0, afterRail=0, pair=0, unsupported=0;
    long early=0, freeDirect=0, earlyFar=0;
    double earlyDistance=1e9;
    string earlyDesc;
    double best=1e9;
    string witness;
    void check(M start){
        total++;
        M m=start;
        int first=0;
        bool touched=false;
        for(int j=1;j<=10;j++){
            Probe o;
            int w=frame(m,o);
            touched|=o.touched;
            if(o.pair){pair++;break;}
            if(w< -1){unsupported++;break;}
            if(w==-1){
                air++;
                if(!first){
                    beforeTurn++;
                    touchedAir+=touched;
                }
                if(first==1184 || first==1196)afterRail++;
                double cost=hypot(m.x-1221.522,m.z+5667.026);
                if(cost<best || j<=7){
                    ostringstream out;
                    out<<setprecision(10)<<start.x<<" "<<start.y<<" "<<start.z<<" "<<start.s<<" "<<start.a
                       <<" after "<<j<<" first "<<first<<" drop "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a;
                    if(cost<best){witness=out.str();best=cost;}
                    if(j<=7){
                        early++;
                        freeDirect+=!first;
                        earlyFar+=first==1184 || first==1196;
                        if(cost<earlyDistance){earlyDesc=out.str();earlyDistance=cost;}
                    }
                }
                break;
            }
            if(w && !first){first=w;direct+=w==1184 || w==1196;}
        }
    }
    void add(const Stats &s){
        total+=s.total; direct+=s.direct; air+=s.air; beforeTurn+=s.beforeTurn;
        touchedAir+=s.touchedAir; afterRail+=s.afterRail; pair+=s.pair; unsupported+=s.unsupported;
        early+=s.early; freeDirect+=s.freeDirect; earlyFar+=s.earlyFar;
        if(s.earlyDistance<earlyDistance){earlyDistance=s.earlyDistance;earlyDesc=s.earlyDesc;}
        if(s.best<best){best=s.best;witness=s.witness;}
    }
    void show(){
        cout<<"early "<<early<<" noTurn "<<freeDirect<<" earlyFar "<<earlyFar<<" nearest "<<earlyDistance<<" "<<earlyDesc<<"\n";
        cout<<"total "<<total<<" firstFar "<<direct<<" air "<<air<<" beforeTurn "<<beforeTurn
            <<" includingFarPush "<<touchedAir<<" afterFar "<<afterRail<<" pairs "<<pair
            <<" unsupported "<<unsupported<<" nearest "<<best<<" "<<witness<<"\n";
    }
};
int main(){
    init();
    // Actual end of 3665, varying yaw only. Keep all signed yaw residues.
    Stats baseline;
    for(int a=-32768;a<=32767;a++)baseline.check({-249.0398712f,-2694.331543f,-5631.786621f,-325.5874634f,a,1498});
    baseline.show();
    // Offset the full segment by the upper radius. Check every quarter unit
    // of X at the original angle, then every trig bin directed into the road
    // and allowed by the 1026 ground-turn angle guard, for the negative sign.
    const auto &t=ts[1026];
    for(bool sweep:{false,true}){
        vector<Stats> stats(1149);
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<=1148;i++){
            float x=-365+i*.25f+50*t.x, z=-5453-i*(272.f/1148)+50*t.z;
            float y=0; int f=floorAt(x,-2400,z,y);assert(f && f<1781);
            for(float s:{-310.f,-320.f,-325.5874634f,-325.7839661f,-331.f}){
                if(!sweep){stats[i].check({x,y,z,s,-2582,f});continue;}
                for(int a=-32768;a<=32767;a+=16)
                    if(turns(1026,a) && t.x*sn(a)+t.z*cs(a)<0)stats[i].check({x,y,z,s,a,f});
            }
        }
        Stats sum;
        for(auto &s:stats)sum.add(s);
        sum.show();
    }
    for(int id:{1026,1184,1196,1193,1194}){
        int d=32768, reflected=0, hits=0;
        for(int a=-32768;a<=32767;a++)if(turns(id,a)){
            reflected++;
            int b=s16(2*ts[id].ang-a);
            for(int goal=-14032;goal<=-14017;goal++)for(int flip:{0,32768}){
                int dist=abs(int(s16(b-goal-flip)));
                d=min(d,dist);
                if(!dist)hits++;
            }
        }
        cout<<id<<" normal "<<ts[id].ang<<" turns "<<reflected<<" hits "<<hits<<" nearest "<<d<<"\n";
    }
    for(int a:{-2582,8508}){
        float s=a<0?-306:306;
        cout<<"yaw "<<a<<" min vx "<<s*sn(a)-10*abs(cs(a))<<" max vz "<<s*cs(a)+10*abs(sn(a))<<"\n";
    }
}
