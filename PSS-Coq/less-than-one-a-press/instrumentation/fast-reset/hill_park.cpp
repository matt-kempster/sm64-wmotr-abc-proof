// Can a glancing ground contact at the bend store speed?
// A prepared state and constant camera, separate from the recorded visits.
// The selected example checks raw stick pairs. Compile without -DNDEBUG.
#ifdef NDEBUG
#error "This calculator needs its checks enabled."
#endif
#include "../late-1042/search/motion.h"

static ofstream traceFile;
struct State {
    float x,y,z,u,v;
    int face,yaw;
};
struct Row {
    int n,dir,wallId;
    State m;
};
static bool slide(State &a,int dir) {
    const auto &t=ts[1404];
    const float old=sqrtf(a.u*a.u+a.v*a.v);
    const float k=sn(dir);
    a.u+=a.v*k*.05f;
    a.v-=a.u*k*.05f;
    const float norm=sqrtf(a.u*a.u+a.v*a.v);
    const float slope=10.f*sqrtf(t.x*t.x+t.z*t.z);
    float f=.98f+.02f*cs(dir);
    a.u=(a.u*old/norm+slope*sn(t.ang))*f;
    a.v=(a.v*old/norm+slope*cs(t.ang))*f;
    a.yaw=angle(a.v,a.u);
    return s16(a.face-a.yaw)==-16384;
}
static int ground(State &a) {
    int w=0;
    for(int j=1;j<=4;j++) {
        a.x+=ts[1404].y*(a.u*.25f);
        a.z+=ts[1404].y*(a.v*.25f);
        if(wall(a.x,a.y+30,a.z,24,j)) return 0;
        w=wall(a.x,a.y+60,a.z,50,j);
        if(w!=783 && w!=784) return 0;
        int turn=abs(int(s16(ts[w].ang-a.face)));
        if(turn<0x2aaa || turn>0x5555) return 0;
        if(floorAt(a.x,a.y,a.z,a.y)!=1404) return 0;
    }
    return w;
}
static double speed(const State &a) {return hypot(double(a.u),double(a.v));}
static pair<int,int> pad[65536];
static vector<Row> run(float start,int bin,bool replay=false,int cam=-1) {
    const auto &w=ts[784];
    State m{};
    m.z=-2010.f;
    m.x=(50-w.z*m.z-w.o)/w.x;
    if(replay) {
        m.x=-5892.94775390625f; m.z=-1855.6265869140625f;
    }
    assert(floorAt(m.x,-4000,m.z,m.y)==1404);
    m.u=start*sn(bin);
    m.v=start*cs(bin);
    m.yaw=angle(m.v,m.u);
    m.face=s16(m.yaw-16384);
    vector<Row> trace={{0,0,0,m}};
    for(int n=1;n<=800;n++) {
        wall(m.x,m.y+60,m.z,50,0);
        wall(m.x,m.y+30,m.z,24,0);
        if(floorAt(m.x,m.y,m.z,m.y)!=1404) break;
        int best=-1;
        State next=m;
        for(int d=0;d<=16384;d+=16) {
            if(cam>=0 && pad[uint16_t(d+m.yaw-cam)]==make_pair(0,0)) continue;
            State b=m;
            if(slide(b,d) && speed(b)>speed(next)) {best=d;next=b;}
        }
        if(best<0) break;
        int id=ground(next);
        if(!id) break;
        m=next;
        trace.push_back({n,best,id,m});
        if(sqrtf(m.u*m.u+m.v*m.v)>=100.f) break; // report before the cap
    }
    return trace;
}
// Every full-stick direction interval covers 16 integer yaw values.
// Count constant camera yaws that can reproduce the entire choice of bins.
static void raw() {
    auto deband=[](int x){return x>=8?x-6:x<=-8?x+6:0;};
    for(int x=-80;x<=80;x++) for(int y=-80;y<=80;y++) {
        if(x*x+y*y>6400) continue;
        float u=deband(x),v=deband(y),s=sqrtf(u*u+v*v);
        if(s<64) continue;
        u*=64/s;v*=64/s;
        int yaw=angle(-v,u);
        for(int i=0;i<16;i++) pad[uint16_t(yaw-i)]={x,y};
    }
}
static vector<int> cameras(const vector<Row> &path) {
    vector<int> cams;
    for(int cam=0;cam<65536;cam++) {
        bool ok=true;
        for(int n=1;n<int(path.size());n++) {
            auto p=pad[uint16_t(path[n].dir+path[n-1].m.yaw-cam)];
            if(p==make_pair(0,0)) {ok=false;break;}
        }
        if(ok) cams.push_back(cam);
    }
    return cams;
}
static void output(const vector<Row> &path,int bin,int cam) {
    cout<<"sample 6408 position start bin "<<bin<<" fixed camera "<<cam<<endl;
    auto a=path[0].m;
    int crossing=0;
    if(traceFile.is_open()) {
        traceFile<<setprecision(10)
          <<"prepared_step,phase,camera,stick_x,stick_y,x,y,z,slide_yaw,face,forward_speed,stored_x,stored_z,floor\n";
    }
    cout<<"seed vector "<<a.u<<" "<<a.v<<" face "<<a.face<<" yaw "<<a.yaw<<endl;
    for(int i=1;i<int(path.size());i++) {
        const auto &r=path[i];
        auto [x,y]=pad[uint16_t(r.dir+a.yaw-cam)];
        auto d=[](int x){return x>=8?x-6:x<=-8?x+6:0;};
        float u=d(x),v=d(y),s=sqrtf(u*u+v*v);
        assert(s>=64 && x*x+y*y<=6400);
        u*=64/s;v*=64/s;
        int dir=uint16_t(angle(-v,u)+cam-a.yaw);
        assert((dir>>4)==(r.dir>>4));
        wall(a.x,a.y+60,a.z,50,0);
        wall(a.x,a.y+30,a.z,24,0);
        assert(floorAt(a.x,a.y,a.z,a.y)==1404);
        assert(slide(a,dir));
        assert(ground(a)==r.wallId);
        assert(a.x==r.m.x && a.y==r.m.y && a.z==r.m.z && a.u==r.m.u && a.v==r.m.v);
        if(traceFile.is_open()) {
            float f=sqrtf(a.u*a.u+a.v*a.v);
            float u=f>100?a.u*100.f/f:a.u,v=f>100?a.v*100.f/f:a.v;
            traceFile<<i<<",charge,"<<cam<<","<<x<<","<<y<<","<<a.x<<","<<a.y<<","<<a.z
                     <<","<<a.yaw<<","<<a.face<<","<<f<<","<<u<<","<<v<<",1404\n";
        }
        if(!crossing && speed(a)*speed(a)>20*(-3879.4-a.y)) {
            crossing=i;
            double h=-(ts[1404].x*double(a.x)+ts[1404].z*double(a.z)+ts[1404].o)/ts[1404].y;
            auto pre=path[i-1].m;
            double h0=-(ts[1404].x*double(pre.x)+ts[1404].z*double(pre.z)+ts[1404].o)/ts[1404].y;
            cout<<"first above threshold "<<i<<" total gain "<<speed(a)*speed(a)-speed(pre)*speed(pre)+20*(h-h0)<<endl;
        }
        if(i==crossing || i<=2 || i%50==0 || i+1==int(path.size()))
            cout<<"  "<<i<<" raw "<<x<<" "<<y<<" yaw "<<a.yaw<<" wall "<<r.wallId<<" pos "<<a.x<<" "<<a.y<<" "<<a.z<<" speed "<<speed(a)<<endl;
    }
}
// Continue a chosen charge with a normal sliding turn. Keep signed
// forward speed separate from the capped vector and the glancing check.
struct Trip {
    State m;
    float fwd;
    int floor=1404,last=0;
};
static Trip cap(State m) {
    float f=sqrtf(m.u*m.u+m.v*m.v);
    if(f>100) {m.u=m.u*100.f/f;m.v=m.v*100.f/f;}
    return {m,f};
}
static bool road(int i) {
    switch(i) {
    case 1389:case 1404:case 1405:case 1407:case 1408:case 1409:
    case 1411:case 1412:case 1416:case 1420:return true;
    default:return false;
    }
}
static bool go(Trip &s,int stickYaw,int cam) {
    auto &a=s.m;
    wall(a.x,a.y+60,a.z,50,0);
    wall(a.x,a.y+30,a.z,24,0);
    int id=floorAt(a.x,a.y,a.z,a.y);
    if(!road(id)) return false;
    auto &t=ts[id];
    int dir=s16(stickYaw+cam-a.yaw);
    float f=cs(dir);
    if(f<0 && s.fwd>=0) f*=.5f+.5f*s.fwd/100.f;
    f=f*.02f+.98f;
    const float old=sqrtf(a.u*a.u+a.v*a.v);
    float p=a.u+a.v*sn(dir)*.05f;
    float q=a.v-p*sn(dir)*.05f;
    float n=sqrtf(p*p+q*q);
    if(n>0 && old>0) {p=p*old/n;q=q*old/n;}
    float g=10.f*sqrtf(t.x*t.x+t.z*t.z);
    p=(p+g*sn(t.ang))*f;
    q=(q+g*cs(t.ang))*f;
    a.yaw=angle(q,p);
    int r=s16(a.face-a.yaw);
    if(r>0 && r<=16384) r=max(0,r-512);
    else if(r<0 && r> -16384) r=min(0,r+512);
    else if(r>16384) r=min(32768,r+512);
    else if(r< -16384) r=max(-32768,r-512);
    a.face=s16(a.yaw+r);
    a.u=p;a.v=q;
    s=cap(a);
    if(abs(r)>16384) s.fwd=-s.fwd;
    int last=0;
    for(int j=1;j<=4;j++) {
        float x=a.x+ts[id].y*(p*.25f),z=a.z+ts[id].y*(q*.25f);
        wall(x,a.y+30,z,24,j);
        last=wall(x,a.y+60,z,50,j);
        float y;
        id=floorAt(x,a.y,z,y);
        if(!road(id) || fabsf(y-a.y)>60) return false;
        a.x=x;a.z=z;a.y=y;
    }
    s.floor=id;
    if(last) {
        int diff=abs(int(s16(ts[last].ang-a.face)));
        if(diff<0x2aaa || diff>0x5555) {
            a.yaw=s16(2*ts[last].ang-a.yaw+32768);
            float v=max(4.f,float(.9*sqrtf(a.u*a.u+a.v*a.v)));
            a.u=v*sn(a.yaw);a.v=v*cs(a.yaw);
            s.last=last;
        }
    }
    return true;
}
// Test the recorded motion separately from the supplied approach. These
// are absolute stick directions from the same fixed-camera model. The
// first phase lasts 1..48 movements, the second up to 48 more.
static void entry(const vector<int> &yaw,int camera,int sample,Trip start) {
    int visits=0,fast=0,near=0,ready=0,best=32768,tests=0,face=0;
    double maxIn=-1000,need=0;
    for(int a:yaw) {
        auto s=start;
        for(int k=1;k<=48;k++) {
            if(!go(s,a,camera)) break;
            for(int b:yaw) {
                tests++;
                auto t=s;
                for(int j=0;j<=48;j++) {
                    auto &r=t.m;
                    if(t.floor==1404) {
                        visits++;
                        if(speed(r)>=21) {
                            fast++;
                            double gap=ts[784].x*r.x+ts[784].z*r.z+ts[784].o-50.;
                            if(abs(gap)<=2) {
                                near++;
                                maxIn=max(maxIn,double(r.u));
                                int diff=abs(int(s16(r.yaw-16272)));
                                if(diff<best) {best=diff;face=r.face;need=speed(r);}
                                if(s16(r.face-r.yaw)==-16384 && r.yaw>=15872 && r.yaw<=16384) ready++;
                            }
                        }
                    }
                    if(j<48 && !go(t,b,camera)) break;
                }
            }
        }
    }
    cout<<"observed "<<sample<<" trials "<<tests<<" visits "<<visits<<" fast "<<fast<<" near "<<near<<" aligned "<<ready;
    if(near) cout<<" best yaw gap "<<best<<" face "<<face<<" speed "<<need<<" max X velocity "<<maxIn;
    cout<<endl;
}
static void release(const vector<Row> &path,int camera) {
    map<int,pair<int,int>> stick;
    vector<int> yaw;
    for(int j=0;j<65536;j+=1024) {
        int w=j;
        while(pad[uint16_t(w)]==make_pair(0,0)) ++w;
        auto [x,y]=pad[uint16_t(w)];
        auto d=[](int v){return v<=-8?v+6:v>=8?v-6:0;};
        float u=d(x),v=d(y),m=sqrtf(u*u+v*v);
        yaw.push_back(angle(-v*(64/m),u*(64/m)));
        stick[yaw.back()]={x,y};
    }
    entry(yaw,camera,6408,{{-5892.94775390625f,-4024.189453125f,-1855.6265869140625f,
        .0001266662875423208f,-2.7208831310272217f,15587,-32768},-2.7208831310272217f});
    entry(yaw,camera,6704,{{-5875.86083984375f,-3940.995849609375f,-2620.158203125f,
        -1.3257747888565063f,-.6055923104286194f,25315,-20855},-1.4575393199920654f,1412});
    entry(yaw,camera,6733,{{-5927.84130859375f,-3982.337646484375f,-2238.990966796875f,
        1.3886241912841797f,23.25443458557129f,-32147,621},-23.29585838317871f});
    double best=-8192;
    int start=0,change=0,one=0,two=0,len=0;
    for(int i=int(path.size())-1;i>=240;i-=4)
    for(int a:yaw) {
        auto s=cap(path[i].m);
        for(int k=1;k<=20;k++) {
            if(!go(s,a,camera)) break;
            if(k%2!=0) continue;
            for(int b:yaw) {
                auto t=s;
                for(int j=0;j<=32;j++) {
                    if(t.m.y>best) {
                        best=t.m.y;start=i;change=k;one=a;two=b;len=k+j;
                    }
                    if(j<32 && !go(t,b,camera)) break;
                }
            }
        }
    }
    assert(start+1==int(path.size()) && best>-3802);
    cout<<"release from "<<start<<" change "<<change<<" sticks "<<one<<" "<<two<<" length "<<len<<" best Y "<<best<<endl;
    cout<<"release sticks "<<stick[one].first<<" "<<stick[one].second<<" then "<<stick[two].first<<" "<<stick[two].second<<endl;
    auto s=cap(path[start].m);
    for(int j=1;j<=len;j++) {
        assert(go(s,j<=change?one:two,camera));
        auto [x,y]=stick[j<=change?one:two];
        if(traceFile.is_open())
            traceFile<<start+j<<",release,"<<camera<<","<<x<<","<<y<<","<<s.m.x<<","<<s.m.y<<","<<s.m.z
                     <<","<<s.m.yaw<<","<<s.m.face<<","<<s.fwd<<","<<s.m.u<<","<<s.m.v<<","<<s.floor<<"\n";
        if(j<3 || j%5==0 || s.last || j==len)
            cout<<j<<" floor "<<s.floor<<" reflection "<<s.last<<" x "<<s.m.x<<" y "<<s.m.y<<" z "<<s.m.z<<" speed "<<speed(s.m)<<" yaw "<<s.m.yaw<<endl;
    }
}
int main(int argc,char**argv) {
    if(argc==2 && string(argv[1])=="--csv") {
        traceFile.open("hill_park_prepared.csv");
        assert(traceFile);
    }
    init();
    raw();cout<<setprecision(10);
    for(int k=0;k<=1024;k++) assert((gArctanTable[k]==112)==(k==11));
    for(int i:{1389,1404,1409}) {
        auto &t=ts[i];
        float g=10.f*sqrtf(t.x*t.x+t.z*t.z);
        double gx=g*sn(t.ang),gz=g*cs(t.ang);
        cout<<"floor "<<i<<" push "<<gx<<" "<<gz<<endl;
        assert(t.y>=.99 && t.y<=1 && abs(gx)<=.35 && gz>=1.05 && hypot(gx,gz)<=1.28);
    }
    for(int i:{783,784}) assert(ts[i].z-.02765*ts[i].x>=0);
    for(float s:{4.f,10.f,16.f,19.f,20.f,21.f,21.5f,22.f,24.f,30.f,40.f}) {
        vector<Row> best;
        for(int bin=15872;bin<=16384;bin+=16) {
            auto r=run(s,bin);
            if(best.empty() || speed(r.back().m)>speed(best.back().m)) best=move(r);
        }
        auto a=best.front().m,b=best.back().m;
        cout<<"seed "<<s<<" yaw "<<a.yaw<<" face "<<a.face<<" updates "<<best.size()-1
          <<" terminal "<<speed(b)<<" delta Z "<<b.z-a.z<<" delta Y "<<b.y-a.y<<endl;
        if(s==22.f) cout<<"  constant camera yaws "<<cameras(best).size()<<endl;
    }
    double highest=-8192;
    int pick=0,cam=0;
    vector<Row> witness;
    for(int bin=16112;bin<=16384;bin+=16) {
        auto r=run(22.f,bin,true);
        auto c=cameras(r);
        auto a=r.front().m,b=r.back().m;
        cout<<"bin "<<bin<<" yaw "<<a.yaw<<" n "<<r.size()-1<<" end "<<speed(b)
            <<" dY "<<b.y-a.y<<" dZ "<<b.z-a.z<<" cameras "<<c.size()<<endl;
        if(!c.empty() && speed(b)>=100 && b.y>highest) {
            highest=b.y;pick=bin;cam=c.front();witness=r;
        }
    }
    for(int bin=16112;bin<=16384;bin+=16) {
        int hits=0;
        for(int yaw=0;yaw<65536;yaw+=1024) {
            auto r=run(22.f,bin,true,yaw);
            auto b=r.back().m;
            if(speed(b)>=100) {
                hits++;
                if(b.y>highest) {
                    highest=b.y;pick=bin;cam=yaw;witness=r;
                }
            }
        }
        cout<<"raw bin "<<bin<<" successful cameras "<<hits<<endl;
    }
    assert(!witness.empty() && cam==10240 && pick==16272 && witness.size()==359);
    output(witness,pick,cam);
    release(witness,cam);
}
