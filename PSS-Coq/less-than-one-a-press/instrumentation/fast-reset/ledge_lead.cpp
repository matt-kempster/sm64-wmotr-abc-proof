// Necessary conditions for an earlier ordinary freefall to reach any of the
// 67 complete raw-stick windows. Reads ledge_histories outputs, no game state.
#include "../late-1042/search/motion.h"

using Key=pair<string,int>;
struct Record {
    float x,y,z,s;
    int yaw,cam;
    float vy;
    int floor,act;
};
struct Target {
    int pairs=0;
    double xl=1e8,xh=-1e8,zl=1e8,zh=-1e8;
    double minRoad=1e8,maxRail=-1e8;
    bool at784=true;
    set<int> rails;
    void add(const vector<string>& row) {
        int count=stoi(row.at(2));
        pairs+=count;
        if (!count) return;
        rails.insert(stoi(row.at(5)));
        at784=at784 && stoi(row.at(3))==1 && stoi(row.at(4))==784;
        xl=min(xl,stod(row.at(24))-.001);
        xh=max(xh,stod(row.at(25))+.001);
        zl=min(zl,stod(row.at(26))-.001);
        zh=max(zh,stod(row.at(27))+.001);
    }
    void vertical(const Tri &wall) {
        // A lower contact with 784 needs feet + 30 within the wall's Y
        // limits. Cover every truncated query in that whole vertical slab.
        // Invert the ledge translation outward, including float rounding.
        for (int iy=wall.low-31; iy<=wall.high-29; ++iy) {
            for (int ix=int(xl+60*wall.x-.001); ix<=int(xh+60*wall.x+.001); ++ix)
            for (int iz=int(zl+60*wall.z-.001); iz<=int(zh+60*wall.z+.001); ++iz) {
                float h;
                int f=floorAt(ix,iy,iz,h);
                assert(f==1389 || f==1404 || f==1410);
                minRoad=min(minRoad,double(h));
            }
            for (int ix=int(xl); ix<=int(xh); ++ix)
            for (int iz=int(zl); iz<=int(zh); ++iz) {
                float h;
                int f=floorAt(ix,iy+160,iz,h);
                assert(f==981 || f==982);
                maxRail=max(maxRail,double(h));
            }
        }
    }
};
static map<Key,Record> starts;
static map<Key,Target> groups;

void readData() {
    ifstream data("ledge-observed.txt");
    Key k; Record p;
    while (data>>k.first>>k.second>>p.x>>p.y>>p.z>>p.s>>p.yaw>>p.vy
               >>p.cam>>p.floor>>p.act) {
        assert(p.y < -3900);
        starts[k]=p;
    }
    assert(data.eof() && starts.size()==12257);
    ifstream table("ledge-histories.csv");
    string line,field;
    getline(table,line);
    while (getline(table,line)) {
        stringstream in(line);
        vector<string> row;
        while (getline(in,field,',')) row.push_back(field);
        assert(row.size()==32);
        groups[{row[0],stoi(row[1])}].add(row);
    }
    assert(groups.size()==2812);
}

// Project velocities and the full grip box onto the downhill tangent to
// 784. Use the most favorable intended angle at each poll, including all
// bins that the camera or raw stick might actually rule out.
struct Bounds { double goalLo,goalHi,runLo,runHi; };
Bounds tangent(const Record &s,const Target &b,int n) {
    const auto &wall=ts[784];
    double a=wall.z,c=-wall.x;
    double goalLo=a*(b.xh-s.x)+c*(b.zl-s.z);
    double goalHi=a*(b.xl-s.x)+c*(b.zh-s.z);
    double p=a*sn(s.yaw)+c*cs(s.yaw);
    double r=a*sn(s.yaw+16384)+c*cs(s.yaw+16384);
    assert(p<0 && s.s+(n+1)*3.86<0);
    // 0.06 total tolerance for single-precision movement, translation and
    // near-normal wall pushes. No other deflections in this subset.
    double lo=-.06,hi=.06;
    for (int j=0;j<=n;++j) {
        double d=j==n?.25:1.;
        double carry=n+.25-j;
        double u=0,v=0;
        for (int yaw=0;yaw<65536;yaw+=16) {
            double t=1.5*carry*p*cs(yaw)+10*d*r*sn(yaw);
            u=min(u,t); v=max(v,t);
        }
        // For the minimum displacement assume the +2 negative-speed
        // adjustment always applies. For the maximum only count a +2 when
        // even the fastest approach toward zero is still below -16.
        bool drag=s.s+(j+1)*3.86 < -14.01;
        lo+=p*d*(s.s+(j+1)*2.35)+u;
        hi+=p*d*(s.s+(j+1)*(drag?2.35:.35))+v;
    }
    return {goalLo,goalHi,lo,hi};
}

// Refine only surviving intersections using the existing static queries.
// The first heading uses the recorded camera, and later ones are intervals.
// A single geometric overlap leaves the action premise to be established.
struct Sample {int x,y;};
map<int,Sample> ring;
int fuzz;
void angleRing() {
    auto adjust=[](int i){return i<=-8?i+6:i>=8?i-6:0;};
    for (int i=-80;i<=80;++i) for (int j=-80;j<=80;++j) {
        float x=adjust(i),y=adjust(j),m=sqrtf(x*x+y*y);
        if (m<64 || i*i+j*j>80*80) continue;
        int a=uint16_t(angle(-y*(64/m),x*(64/m)));
        ring.emplace(a,Sample{i,j});
    }
    int last=ring.rbegin()->first-65536,gap=0;
    for (auto [a,pad]:ring) { gap=max(gap,a-last); last=a; }
    fuzz=16*((gap+31)/32);
    cerr<<"full magnitude ring: "<<ring.size()<<" angles, maximum gap "<<gap<<"\n";
}

struct Span {
    float x,y,z,s;
};
bool continuation(Span &p,int j,int yaw,int d,bool last,const Target &g,bool trace=false) {
    int high=wall(p.x,p.y+60,p.z,50,0);
    int low=wall(p.x,p.y+30,p.z,24,0);
    if ((high && high!=784) || (low && low!=784)) return false;
    if (p.s>=-.35f) return false;
    p.s+=.35f;
    p.s+=cs(d)*1.5f;
    if (p.s< -16.f) p.s+=2;
    float side=sn(d)*10;
    float vx=p.s*sn(yaw)+side*sn(yaw+16384);
    float vz=p.s*cs(yaw)+side*cs(yaw+16384);
    for (int q=1;q<=(last?1:4);++q) {
        float ix=p.x+vx/4,iz=p.z+vz/4;
        p.x=ix; p.z=iz; p.y-=j;
        assert(p.x>-7100 && p.x< -5400 && p.z>-3600 && p.z< -1450);
        int hi=wall(p.x,p.y+150,p.z,50,q),lo=wall(p.x,p.y+30,p.z,50,q);
        float road;
        if (!floorAt(p.x,p.y,p.z,road) || p.y<=road || hi) return false;
        if (trace) {
            cerr<<setprecision(10)<<" q="<<4*j+q<<" wall="<<lo
                <<" feet="<<p.y<<" roadGap="<<p.y-road;
            if (lo) {
                float top;
                int rail=floorAt(p.x-ts[lo].x*60,p.y+160,p.z-ts[lo].z*60,top);
                assert(rail);
                cerr<<" rail="<<rail<<" excess="<<top-p.y-100
                    <<" dot="<<(p.x-ix)*vx+(p.z-iz)*vz;
            }
            cerr<<"\n";
        }
        if (!last) {
            if (lo) {
                if (lo!=784) return false;
                float top;
                int rail=floorAt(p.x-ts[lo].x*60,p.y+160,p.z-ts[lo].z*60,top);
                if ((p.x-ix)*vx+(p.z-iz)*vz<=0 && rail && top-p.y>100) return false;
            }
        } else {
            if (lo!=784 || (p.x-ix)*vx+(p.z-iz)*vz>0) return false;
            float x=p.x-ts[lo].x*60,z=p.z-ts[lo].z*60,h;
            if (x<g.xl+.002 || x>g.xh-.002 || z<g.zl+.002 || z>g.zh-.002) return false;
            int rail=floorAt(x,p.y+160,z,h);
            if (!g.rails.count(rail) || h-p.y<=100) return false;
            int face=ts[lo].ang+32768;
            float after;
            if (floorAt(x+14*sn(face),h,z+14*cs(face),after)!=982) return false;
            p.x=x; p.z=z;
        }
    }
    return true;
}

bool overlaps(const Record &s,const Target &b,int n) {
    for (auto [a,pad]:ring) {
        Span p{s.x,s.y,s.z,s.s};
        if (!continuation(p,0,s.yaw,a+s.cam-s.yaw,false,b)) continue;
        for (int mid=0;mid<(n==2?65536:1);mid+=512) {
            Span r=p;
            if (n==2 && !continuation(r,1,s.yaw,mid,false,b)) continue;
            for (int last=0;last<65536;last+=512) {
                Span q=r;
                if (!continuation(q,n,s.yaw,last,true,b)) continue;
                bool covered=true;
                for (int u=n==2?-fuzz:0;u<=(n==2?fuzz:0) && covered;u+=16) {
                    Span m=p;
                    if (n==2 && !continuation(m,1,s.yaw,mid+u,false,b)) {
                        covered=false;
                        break;
                    }
                    for (int v=-fuzz;v<=fuzz;v+=16) {
                        Span f=m;
                        if (!continuation(f,n,s.yaw,last+v,true,b)) {
                            covered=false;
                            break;
                        }
                    }
                }
                if (!covered) continue;
                cerr<<"first "<<pad.x<<","<<pad.y<<" mid "<<mid<<" last "<<last
                    <<setprecision(11)<<" nominal "<<q.x<<" "<<q.y<<" "<<q.z<<"\n";
                Span w{s.x,s.y,s.z,s.s};
                bool ok=continuation(w,0,s.yaw,a+s.cam-s.yaw,false,b,true);
                if (n==2) ok=ok && continuation(w,1,s.yaw,mid,false,b,true);
                ok=ok && continuation(w,n,s.yaw,last,true,b,true);
                assert(ok);
                return true;
            }
        }
    }
    return false;
}

int main() {
    init();
    readData();
    angleRing();
    const auto &wall=ts[784];
    map<pair<int,string>,int> totals;
    int windows=0;
    cout<<"route,target,n,earlier,yStart,yContact,minRoad,maxFeet,goalLo,goalHi,runLo,runHi,earlierGrabs,result\n"
        <<setprecision(12);
    for (const auto &[key,bin]:groups) if (bin.pairs==65536) {
        auto [name,N]=key;
        ++windows;
        Target b=bin;
        assert(b.at784);
        b.vertical(wall);
        // At n>=10, loss >= 190 and all starts below -3900. A contact
        // below -4090 is outside 784 even before the road test.
        assert(wall.low-30 > -4090);
        for (int n=1;n<=9;++n) {
            Key prior{name,N-n};
            auto s=starts.at(prior);
            assert(s.vy==0);
            double y=s.y-n*(2*n-1);
            string result;
            Bounds limits{};
            int prev=groups.at(prior).pairs;
            if (y<=b.minRoad) result="road";
            else if (y>=b.maxRail-100) result="rail";
            else {
                assert(n<=2);
                limits=tangent(s,b,n);
                if (limits.runLo>limits.goalHi) result="long";
                else if (limits.runHi<limits.goalLo) result="short";
                else if (prev==65536) result="first";
                else {
                    result="open";
                    cerr<<name<<" "<<N<<" n="<<n<<" ";
                    if (!overlaps(s,b,n)) throw runtime_error("Missing geometric intersection");
                }
            }
            totals[{min(n,3),result}]++;
            cout<<name<<','<<N<<','<<n<<','<<N-n<<','<<s.y<<','<<y<<','<<b.minRoad
                <<','<<b.maxRail-100<<','<<limits.goalLo<<','<<limits.goalHi
                <<','<<limits.runLo<<','<<limits.runHi<<','<<prev<<','<<result<<'\n';
        }
    }
    assert(windows==67);
    for (auto [k,n]:totals) cerr<<k.first<<" "<<k.second<<" "<<n<<"\n";
}
