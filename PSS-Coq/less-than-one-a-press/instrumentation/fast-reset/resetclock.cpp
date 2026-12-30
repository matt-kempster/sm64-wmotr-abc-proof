// Work backward from the 15 recorded 1541 / 1220 landing cells.
// The incoming slide may have started after any number of earlier resets.
// Keep the last landing quarter, number of complete movements since the
// bounce and vertical sign attached to the inverse. No cancelled quarters.
#define PSS_LEADPROJECTION_LIBRARY
#include <iomanip>
#include <fstream>
#include <sstream>
#include "leadprojection.cpp"
namespace clockbox {
struct Cell{int f,x,z;float h;};
vector<Cell> cells(){
    vector<Cell> v;
    for(int x:{1470,1471,1472,1476})for(int z=x==1476?-2788:2*(x-1470)-2787;z<=-2783;z++){
        int f=x==1476?1541:1220;
        float h=ts[f].floor(x,z),u;
        assert(ts[f].contains(x,z)&&floorAt(x,h,z,u)==f&&h==u);
        v.push_back({f,x,z,h});
    }
    assert(v.size()==15);
    return v;
}
const I err(-.002f,.002f);
void backward(Step &p,I x,I z,I lift,int qs,bool stop,vector<Step>* path=nullptr){
    auto wall=[&](float up,float r){
        if(path)path->push_back(p);
        assert(undo(p,up,r));
    };
    for(int q=0;q<qs;q++){
        wall(30,50);wall(150,50);
        p.x=p.x-x;p.z=p.z-z;
        p.y=p.y-lift*.25f+err;
    }
    if(!stop){wall(30,24);wall(60,50);}
}
bool gap(Step p){
    return p.x.l>=2277&&p.x.h<=3500&&p.y.l>=-7600&&p.y.h<=-1510&&
        p.z.l>=-2808&&p.z.h<=-970;
}
// Test the entire 15-cell hull, including holes. At -75 on landing
// the four previous velocities must be between -75 and -75+4*i.
// Use a generous 80-unit downward tolerance before snapping to the road.
// Use bins for the measurement before the landing snap. A landing on
// quarter q need not come from the old quarter-two pre-landing cuboid.
const Goal landing{{{1470,1477},{-2023,-1942},{-2789,-2783}},{290,293},0,-23728,-22689,true};
vector<I> dx(34,0),dz(34,0);
void initialise(){
    for(int i=0;i<=33;i++){
        dx[i]=travel(true,landing,i,513*i);
        dz[i]=travel(false,landing,i,513*i);
    }
}
Step previous(int q,int h){
    Step p=landing.p;
    p.y={float(-1953-h),float(-1942-h)};
    backward(p,dx[0],dz[0],-75,q,false);
    return p;
}
void check(){
    for(auto c:cells())assert(c.h>=-1943&&c.h<=-1942);
    for(int q=1;q<=4;q++)for(int h=0;h<80;h+=10){
        Step p=previous(q,h);
        for(int i=1;i<=4;i++)
            backward(p,dx[i],dz[i],{-75.f,-75.f+4*i},4,i==4);
        assert(gap(p));
    }
}
// Invert the uninterrupted suffix until the first rebound. Retain
// each possible contact floor separately even if a box contains holes.
string earlier(int j,int n,int q,string &boxes){
    Step p=previous(q,0);
    for(int h=10;h<80;h+=10){
        auto a=previous(q,h);
        p.x=hull(p.x,a.x);p.y=hull(p.y,a.y);p.z=hull(p.z,a.z);
    }
    vector<Step> path;
    for(int i=1;i<=n;i++)backward(p,dx[i],dz[i],lead::vy(j,n-i),4,false,&path);
    path.push_back(p);
    assert(path.size()==size_t(10*n+1));
    // In j-1 whole movements plus 1..4 quarters, the first impact
    // occurs below departure Y by a known amount before the snap.
    float d=2.f*(j-1)*(j-2);
    I release=p.y+I(d+j-1-80.f,d+4*(j-1))+I(-.1f,.1f);
    // Intersect the outward inverse with the direct vertical sum.
    // The sums are multiples of 1/8 and the complete arc has at most
    // 136 quarters. ResetChain bounds binary32 error by 1/2048 each.
    float vertical=0;
    for(int i=0;i<=n;i++)vertical+=lead::vy(j,i)*(i==n?q*.25f:1.f);
    release.h=min(release.h,-1942.f-vertical+d+4*(j-1)+.125f);
    assert(release.h < -246.75f);
    ostringstream out;out<<setprecision(12);
    out<<q<<','<<j<<','<<n<<','<<n+j<<','<<p.x.l<<','<<p.x.h<<','<<p.y.l<<','<<p.y.h<<','
       <<p.z.l<<','<<p.z.h<<','<<290.-.16*(n+1)<<','<<293.+2.86*(n+1)<<','
       <<landing.lo-513*(n+1)<<','<<landing.hi+513*(n+1)<<','<<release.l<<','<<release.h<<',';
    bool space=false;
    ostringstream record;record<<setprecision(16);
    for(int f:supports(p,true)){
        // Floor queries truncate toward zero. Keep a whole unit on
        // both sides of zero when an integer bound includes it.
        auto& t=ts[f];
        int x0=8193,x1=-8193,z0=8193,z1=-8193,count=0;
        float low=1e6f,high=-1e6f;
        auto a=t.v[0],b=t.v[1],c=t.v[2];
        int xl=max(int(p.x.l),min({a.x,b.x,c.x})),xh=min(int(p.x.h),max({a.x,b.x,c.x}));
        int zl=max(int(p.z.l),min({a.z,b.z,c.z})),zh=min(int(p.z.h),max({a.z,b.z,c.z}));
        for(int x=xl;x<=xh;++x)for(int z=zl;z<=zh;++z){
            if(!t.contains(x,z))continue;
            float y=t.floor(x,z);
            if(!p.y.meets(y)||y+vertical< -2023.125f||y+vertical> -1941.875f)continue;
            low=min(low,y);high=max(high,y);count++;
            x0=min(x0,x);x1=max(x1,x);z0=min(z0,z);z1=max(z1,z);
        }
        if(!count)continue;
        I releaseBand=I(low,high)+I(d+j-1-80.f,d+4*(j-1))+I(-.1f,.1f);
        record<<q<<','<<j<<','<<n<<','<<f<<','<<count<<','
              <<x0-int(x0<=0)<<','<<x1+int(x1>=0)<<','<<low<<','<<high<<','
              <<z0-int(z0<=0)<<','<<z1+int(z1>=0)<<','<<max(release.l,releaseBand.l)<<','
              <<min(release.h,releaseBand.h)<<',';
        cone::Case candidate{j,n,f,x0-int(x0<=0),x1-int(x1<0),z0-int(z0<=0),z1-int(z1<0),low,high,count};
        int first=landing.lo-513*(n+1),last=landing.hi+513*(n+1);
        auto passes=[&](cone::Case c,int l,int r){
            return projection::accepts_chain(c,l,r,path,path.front().y,
                    landing.lo,landing.hi,289.999,293.001,1);
        };
        if(passes(candidate,first,last)){
            // Split X/Z only for the onward test. Keep the outer
            // bounds of the entire original group in the output.
            vector<cone::Case> tiles;
            for(int x=candidate.x;x<=candidate.X;x+=96)
            for(int z=candidate.z;z<=candidate.Z;z+=96){
                auto c=candidate;
                c.x=x;c.z=z;c.X=min(c.X,x+95);c.Z=min(c.Z,z+95);
                int xmin=max(xl,c.x-int(c.x>0)),xmax=min(xh,c.X+1);
                int zmin=max(zl,c.z-int(c.z>0)),zmax=min(zh,c.Z+1);
                c.low=1e6f;c.high=-1e6f;
                for(int u=xmin;u<=xmax;u++)for(int v=zmin;v<=zmax;v++){
                    if(!t.contains(u,v))continue;
                    float h=t.floor(u,v);
                    if(h<low||h>high)continue;
                    c.low=min(c.low,h);c.high=max(c.high,h);
                }
                if(c.low<=c.high)tiles.push_back(c);
            }
            assert(!tiles.empty());
            int a=0,b=-1;
            for(int l=first;l<=last;l+=512){
                int r=min(l+511,last);
                if(!passes(candidate,l,r))continue;
                if(none_of(tiles.begin(),tiles.end(),[&](auto c){return passes(c,l,r);}))continue;
                if(b+1!=l||b==-1){
                    if(b!=-1)record<<a<<".."<<b<<" ";
                    a=l;
                }
                b=r;
            }
            if(b!=-1)record<<a<<".."<<b;
        }
        record<<'\n';
        if(space)out<<' ';
        out<<f;space=true;
    }
    boxes=record.str();
    return out.str();
}
}
int main(int argc,char**argv){
    assert(argc==2);
    setup();using namespace clockbox;
    initialise();check();projection::initPrices();
    vector<array<int,3>> work;
    for(int q=1;q<=4;q++)for(int j=1;j<=33;j++)for(int n=1;n+j<=33;n++)
        if(lead::vy(j,n)==-75)work.push_back({j,n,q});
    assert(work.size()==260);
    vector<string> rows(work.size()),boxes(work.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(work.size());i++){
        auto [j,n,q]=work[i];rows[i]=earlier(j,n,q,boxes[i]);
    }
    cout<<"landing_q,bounce_update,subsequent_moves,prelanding_timer,x_lo,x_hi,y_lo,y_hi,z_lo,z_hi,bounce_speed_lo,bounce_speed_hi,bounce_yaw_lo,bounce_yaw_hi,launch_y_lo,launch_y_hi,bounce_faces\n";
    for(auto &s:rows)cout<<s<<"\n";
    ofstream f(argv[1]);assert(f);
    f<<"landing_q,bounce_update,subsequent_moves,floor,queries,x_lo,x_hi,y_lo,y_hi,z_lo,z_hi,launch_y_lo,launch_y_hi,flight_yaw_intervals\n";
    for(auto &s:boxes)f<<s;
    f.close();assert(f);
}
