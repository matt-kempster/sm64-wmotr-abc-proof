// Is an entire raw-stick cell compatible with a one-update freefall grab?
// The premise is a necessary action change, never a reached state. This
// program reads observed controller histories, calculates, and writes CSV.
#include "../late-1042/search/motion.h"

struct Pad { int x, y, yaw, weight; float mag; };
struct Row { string route; int sample; M m; float vy; int cam, act; };
struct Grab {
    int q, lower, rail, end;
    float gap, excess, vx, vz, x, y, z;
};
using Key = tuple<int,int,int,int>;
struct Result {
    int count=0;
    Pad p{};
    Grab hit{};
    float worstGap=1e9f, worstExcess=1e9f;
    float xmin=1e9f, xmax=-1e9f, zmin=1e9f, zmax=-1e9f;
    float vxmin=1e9f, vxmax=-1e9f, vzmin=1e9f, vzmax=-1e9f;
};

vector<Pad> sticks() {
    // All signed-byte pairs including the full dead zone. Coalesce only
    // pairs whose angle and magnitude match *before* camera rotation.
    map<pair<int,float>,Pad> bins;
    auto adjust = [](int i) { return i <= -8 ? i+6 : i >= 8 ? i-6 : 0; };
    for (int i=-128; i<128; ++i) for (int j=-128; j<128; ++j) {
        float x=adjust(i), y=adjust(j), s=sqrtf(x*x+y*y);
        if (s>64) { x*=64/s; y*=64/s; s=64; }
        int a=angle(-y,x);
        float mag=(s/64)*(s/64);
        Pad &p=bins[{a,mag}];
        if (!p.weight) p={i,j,a,0,mag};
        ++p.weight;
    }
    vector<Pad> out;
    for (auto const &[key,p]:bins) out.push_back(p);
    return out;
}

struct West {
    // Before a lower-wall correction, how far from 785/1130 is Mario?
    // Distance to their infinite planes is a relaxation of a triangle hit.
    float minDot=1e9f, minGap=1e9f, minAir=1e9f;
    int touched=0, open=0, toGrab=0;
};
bool grab(const Row &r, const Pad &p, Grab &g, West *west) {
    M m=r.m;
    int d=p.yaw+r.cam-m.a;
    float f=m.s<0 ? min(0.f,m.s+.35f) : max(0.f,m.s-.35f);
    f+=p.mag*cs(d)*1.5f;
    if (f>32) f-=1;
    if (f< -16) f+=2;
    float side=p.mag*sn(d)*10;
    float vx=f*sn(m.a)+side*sn(m.a+16384);
    float vz=f*cs(m.a)+side*cs(m.a+16384);
    assert(r.vy==0 && m.y< -3900);
    for (int q=1; q<=4; ++q) {
        float ix=m.x+vx/4, iz=m.z+vz/4;
        float x=ix, z=iz, y=m.y+r.vy/4;
        int upper=wall(x,y+150,z,50,q);
        float gap=1e9f;
        if (west && z<=-1778 && z>=-2797) {
            for (int i:{785,1130}) {
                const auto &a=ts[i];
                gap=min(gap,a.x*x+a.z*z+a.o-50);
                west->minDot=min(west->minDot,vx*a.x+vz*a.z);
            }
            west->minGap=min(west->minGap,gap);
        }
        int lower=wall(x,y+30,z,50,q);
        if (west && lower) west->touched+=p.weight;
        float road;
        // In this rectangle no ceiling triangle descends below -3650.
        assert(x>-7100 && x< -5400 && z>-3600 && z< -1450);
        int fl=floorAt(x,y,z,road);
        assert(fl);
        if (y<=road) return false;
        if (west) {
            west->minAir=min(west->minAir,gap);
            if (!upper && lower) west->open+=p.weight;
        }
        if (!upper && lower && (x-ix)*vx+(z-iz)*vz<=0) {
            if (west) west->toGrab+=p.weight;
            float a=x-ts[lower].x*60, b=z-ts[lower].z*60, top;
            int rail=floorAt(a,y+160,b,top);
            if (rail && top-y>100) {
                int facing=ts[lower].ang+32768;
                float h;
                int end=floorAt(a+14*sn(facing),top,b+14*cs(facing),h);
                g={q,lower,rail,end,y-road,top-y-100,vx,vz,a,top,b};
                return true;
            }
        }
        m.x=x; m.z=z;
    }
    return false;
}

void screen(Row r, const vector<Pad>& pads, string& lines) {
    M &m=r.m;
    assert(m.y==ts[m.f].floor(int(m.x),int(m.z)));
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    float h;
    int f=floorAt(m.x,m.y,m.z,h);
    assert(f);
    map<Key,Result> groups;
    int total=0;
    West diag;
    bool west = r.route=="183" || r.route=="204";
    for (const Pad& p:pads) {
        Grab g;
        if (!grab(r,p,g,west ? &diag : nullptr)) continue;
        Result &s=groups[{g.q,g.lower,g.rail,g.end}];
        total+=p.weight;
        s.count+=p.weight;
        s.worstGap=min(s.worstGap,g.gap);
        s.worstExcess=min(s.worstExcess,g.excess);
        s.xmin=min(s.xmin,g.x); s.xmax=max(s.xmax,g.x);
        s.zmin=min(s.zmin,g.z); s.zmax=max(s.zmax,g.z);
        s.vxmin=min(s.vxmin,g.vx); s.vxmax=max(s.vxmax,g.vx);
        s.vzmin=min(s.vzmin,g.vz); s.vzmax=max(s.vzmax,g.vz);
        if (g.gap>s.hit.gap) { s.p=p; s.hit=g; }
    }
    if (r.sample==6569 && r.route=="belly") {
        Grab g;
        Pad p{67,31,angle(-25,61),1,1.f};
        bool yes=grab(r,p,g,nullptr);
        assert(yes && total==27087 && g.x==-5822.54541015625f &&
               g.y==-3881.033203125f && g.z==-2228.388427734375f);
        cerr<<"6569, stick (67,31): "<<yes<<" total "<<total<<setprecision(11);
        if (yes) cerr<<" grab "<<g.rail<<" at "<<g.x<<" "<<g.y<<" "<<g.z;
        cerr<<"\n";
    }
    if (!total) groups[{}]={};
    ostringstream o;
    for (const auto& [k,s]:groups) {
        const auto& g=s.hit;
        o<<setprecision(10)<<r.route<<','<<r.sample<<','<<s.count<<','<<g.q<<','
         <<g.lower<<','<<g.rail<<','<<g.end<<','<<s.p.x<<','<<s.p.y<<','
         <<g.gap<<','<<g.excess<<','<<g.vx<<','<<g.vz<<','<<g.x<<','<<g.y<<','<<g.z<<','
         <<diag.minDot<<','<<diag.minGap<<','<<diag.minAir<<','
         <<diag.touched<<','<<diag.open<<','<<diag.toGrab<<','
         <<s.worstGap<<','<<s.worstExcess<<','
         <<s.xmin<<','<<s.xmax<<','<<s.zmin<<','<<s.zmax<<','
         <<s.vxmin<<','<<s.vxmax<<','<<s.vzmin<<','<<s.vzmax<<'\n';
    }
    lines=o.str();
}

int main() {
    init();
    for (const auto &t:ts) if (t.y<-.01) {
        int l=8192,u=-8192,b=8192,a=-8192,h=8192;
        for (auto v:t.v) {
            l=min(v.x,l); u=max(v.x,u); b=min(v.z,b); a=max(v.z,a); h=min(h,v.y);
        }
        assert(l> -5400 || u< -7100 || b> -1450 || a< -3600 || h>=-3650);
    }
    auto pads=sticks();
    ifstream in("ledge-observed.txt");
    vector<Row> rows;
    Row r;
    while (in>>r.route>>r.sample>>r.m.x>>r.m.y>>r.m.z>>r.m.s>>r.m.a
             >>r.vy>>r.cam>>r.m.f>>r.act) {
        if (r.m.z<=-1600) rows.push_back(r);
    }
    assert(in.eof() && !rows.empty());
    cerr<<rows.size()<<" near-rail samples, "<<pads.size()<<" distinct stick pairs after mapping\n";
    vector<string> lines(rows.size());
    #pragma omp parallel for schedule(dynamic)
    for (int i=0; i<int(rows.size()); ++i) screen(rows[i],pads,lines[i]);
    cout<<"route,sample,pairs,q,wall,rail,end,sx,sy,roadGap,railExcess,vx,vz,grabX,grabY,grabZ,minDot,minGap,minAir,touched,open,toGrab,minGapRoad,minExcessRail,xMin,xMax,zMin,zMax,vxMin,vxMax,vzMin,vzMax\n";
    for (auto &s:lines) cout<<s;
}
