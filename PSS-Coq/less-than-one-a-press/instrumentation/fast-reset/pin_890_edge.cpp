// Backward departures along the 890/1183 rail and the separate 1188 close pass.
// Angular and speed changes in the surveys are diagnostic, not pad histories.
// See ../../docs/before1050.md for the search domain and limits.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
// Keep sign and magnitude fixed at the measured 890 departure.
// Translate the departure parallel to the wall, resolving the road height.
const M turn890{2225,-1948.514404296875f,-2838.124267578125f,-302.3434753417969f,24790,1584};
const M turn1186{2207.631103515625f,-2165.172119140625f,-4599.47509765625f,-310.3434753417969f,24912,1621};
const M close1541{1476.83837890625f,-1942.6053466796875f,-2786.004150390625f,296.88592529296875f,-4196,1541};
struct Watch : Quiet {
    bool end=false;
    void touch(int,float,int id,float,float,float){
        if(id==894 || id==893)end=true;
    }
};
bool hold(M m){
    return trial(m,315.1f)>0 && m.s>=315.1f && m.f==1541 && m.x>1478 && m.x<1481 && m.z<-2785;
}
void sweep(int lo,int hi,int step){
    map<int,int> turns;
    int checked=0,push=0,road=0,sw=0,goal=0;
    float dz=1e9f, best=1e9f;
    M best0{},best1{},best2{};
    for(int i=0;i<=4*1233;i++){
        M a=turn890;
        a.z=-2810-i*.25f;
        a.f=floorAt(a.x,-1880,a.z,a.y);
        if(a.f!=1583 && a.f!=1584)continue;
        for(a.a=lo;a.a<=hi;a.a+=step){
            M m=a;
            checked++;
            Watch w;
            bool arrived=false;
            for(int j=1;j<=20;j++){
                int b=frame(m,w);
                if(b<0){turns[b]++;break;}
                if(deck(m.f)){
                    arrived=true;
                    float d=hypotf(m.x-1480,m.z+2786.16f);
                    if(d<best){best=d;best0=a;best1=m;}
                }
                if(b){
                    turns[b]++;
                    if(m.s>0 && sn(m.a)<0 && cs(m.a)<0){
                        sw++;
                        if(fabsf(a.z-turn890.z)<dz){best2=a;dz=fabsf(a.z-turn890.z);}
                        if(deck(m.f) && hold(m))goal++;
                    }
                    break;
                }
            }
            push+=w.end;
            road+=arrived;
        }
    }
    printf("yaw %d..%d by %d checked %d road %d end push %d sw %d hold %d\n",lo,hi,step,checked,road,push,sw,goal);
    assert(sw==0 && checked==4928*((hi-lo)/step+1));
    for(auto [k,v]:turns)printf("%d=%d ",k,v);
    printf("\nmin dist %.8f",best);best0.print();printf(" to");best1.print();puts("");
    if(sw){printf("nearest SW dz %.5f",dz);best2.print();puts("");}
}

struct Probes : Quiet {
    float x=0,z=0;
    void step(int q,float X,float,float Z,int,float,float){
        if(q==4)x=X,z=Z;
    }
};
void solve(){
 int hits=0,exact=0,holds=0,drops=0;
 int lows=0,highs=0;
 int byYaw=0,byX=0,minDX=401;
 int byZ=0, byBoth=0;
 float distance=1e9;
 M nearest{}, source{};
 // Coarse diagnostic grid on the road. Visit closest points first.
 vector<tuple<int,int,int>> changes;
 for(int x=1;x<=60;x++)for(int z=1;z<=50;z++)changes.emplace_back(x*x+z*z,x,z);
 sort(changes.begin(),changes.end());
 M example{};
 float minv=1000,maxv=0;
 // Look for x=1456 on quarter four of movement four. Search for one
 // bracket only. No claim of global monotonicity or completeness.
 for(int h=24000;h<=25280;h+=16){
    for(int zz=-3950;zz<=-3350;zz++){
        M a=turn890; a.z=zz; a.a=h;
        a.f=floorAt(a.x,-1880,a.z,a.y);
        if(a.f!=1583&&a.f!=1584)continue;
        auto last=[&](float v){
           M m=a;m.s=-v;
           for(int i=0;i<3;i++)if(frame(m))return 0.f;
           Probes p;frame(m,p);return p.x;
        };
        float lo=285.633423f,hi=320;
        if(last(lo)<1456||last(hi)>1456)continue;
        while(nextafterf(lo,hi)!=hi){
            float mid=(hi+lo)*.5f;
            if(last(mid)>1456)lo=mid;else hi=mid;
        }
        if(last(hi)!=1456)continue;
        exact++;
        M m=a;m.s=a.s=-hi;
        for(int j=0;j<3;j++)frame(m);
        Probes p;int r=frame(m,p);
        if(r!=894)continue;
        hits++;
        bool ok=hold(m);holds+=ok;
        assert(m.x==1456 && m.z==-2760 && m.a==-h && m.f==1220);
        minv=min(minv,m.s);maxv=max(maxv,m.s);
        if(hits==1 || (h==24784&&zz==-3640)){
            printf("edge ");a.print();printf(" proposed %.9g %.9g 894",p.x,p.z);m.print();printf(" holds %d",ok);
            puts("");
        }
        // Diagnostic only. Compare changing facing with moving the same
        // exit east. Keep the granted immediate transition to braking.
        for(int b=-32768;b<32768;b+=16){
            M q=m;q.a=b;
            if(hold(q)){byYaw++;break;}
        }
        for(int d=1;d<=400;d++){
            M q=m;q.x+=d*.25f;
            if(!hold(q))continue;
            byX++;
            if(d<minDX){minDX=d;example=q;}
            break;
        }
        for(int d=1;d<=200;d++){
            M q=m;q.z-=d*.25f;
            q.f=floorAt(q.x,q.y,q.z,q.y);
            if(hold(q)){byZ++;break;}
        }
        for(auto [r,x,z]:changes){
            M q=m;q.x+=x;q.z-=z;
            q.f=floorAt(q.x,q.y,q.z,q.y);
            if(!hold(q))continue;
            byBoth++;
            if(r<distance){distance=r;nearest=q;source=a;}
            break;
        }
        // Trace the first quarter, even if the immediate switch to braking
        // were free. Compare it with continuing normal deceleration.
        for(int brake=0;brake<=1;brake++){
            M q=m;
            wall(q.x,q.y+60,q.z,50,0);
            wall(q.x,q.y+30,q.z,24,0);
            float y;int f=floorAt(q.x,q.y,q.z,y);
            assert(f==1220 && q.x==1456 && q.z==-2760);
            if(brake){q.s-=.4f;q.s+=5.3f*fabsf(ts[f].z);}
            else q.s-=1.f;
            float scale=q.s*ts[f].y*.25f;
            assert(68<=scale && scale<=80);
            float x=q.x+ts[f].y*((q.s*sn(q.a))*.25f);
            float z=q.z+ts[f].y*((q.s*cs(q.a))*.25f);
            const double reference=double(q.s)*ts[f].y/4;
            assert(reference>=68 && reference<=80);
            assert(fabs(x-(1456+reference*sn(q.a)))<.24 && fabs(z-(-2760+reference*cs(q.a)))<.24);
            assert(x>=1394 && x<=1413 && z>=-2822 && z<=-2803);
            float before=x;
            int w=wall(x,q.y+30,z,24,1);
            lows+=w==893 || w==894;
            assert(x==before && fabsf(z+2786)<.002f);
            w=wall(x,q.y+60,z,50,1);
            highs+=w==893 || w==894;
            assert(x==before && fabsf(z+2760)<.002f);
            drops+=floorAt(x,q.y,z,y)==1653;
        }
    }
 }
 printf("exact %d 894 %d holds %d speed %.9f..%.9f, lower %d upper %d drops %d\n",
        exact,hits,holds,minv,maxv,lows,highs,drops);
 printf("yaw alternatives %d east alternatives %d",byYaw,byX);
 if(byX){printf(" least %.2f at",minDX*.25f);example.print();}
 puts("");
 printf("south alternatives %d both %d",byZ,byBoth);
 if(byBoth){
     printf(" nearest %.6f from",sqrtf(distance));source.print();printf(" shifted");nearest.print();puts("");
     int moves=trial(nearest,315.1f,1);
     printf("after %d moves",moves);nearest.print();
 }
 puts("");
 assert(!byX && !byZ && !byYaw && byBoth==2146 && distance==290);
 assert(exact==15047 && hits==2283 && holds==0 && drops==2*hits && lows==drops && highs==drops);
}
int main(){
    init();
    M m=turn1186;
    for(int i=3681;i<=3692;i++){
        int b=frame(m);
        printf("%d %d",i,b);m.print();puts("");
        if(i==3688)assert(b==890 && m.x==turn890.x && m.y==turn890.y && m.z==turn890.z && m.f==turn890.f && m.a==turn890.a && m.s==turn890.s);
    }
    int cnt=0;
    for(int h=-32768;h<32768;h++){
        M u=close1541;u.a=h;
        bool works=hold(u);cnt+=works;
        assert(works==(h>=-25040 && h<=-24049));
    }
    printf("3682: %d headings, own heading %d\n",cnt,hold(close1541));
    sweep(24790,24790,1);
    sweep(24000,24975,16);
    sweep(16384,32767,16);
    solve();
}
