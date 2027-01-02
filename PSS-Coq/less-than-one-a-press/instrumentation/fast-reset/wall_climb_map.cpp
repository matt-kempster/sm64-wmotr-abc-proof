// Map possible low-speed contact strips using the shared JP/US PSS mesh.
// Only geometry and the repeated angle equation are queried. No player
// positions are injected into a game and no input history is inferred.
#include "../late-1042/search/motion.h"

struct Strip {
    int count=0, sample=0;
    int xmin=9999,xmax=-9999,zmin=9999,zmax=-9999;
    float ymin=9999,ymax=-9999;
    void add(int x,float y,int z) {
        ++count; xmin=min(xmin,x); xmax=max(xmax,x);
        ymin=min(ymin,y); ymax=max(ymax,y); zmin=min(zmin,z); zmax=max(zmax,z);
    }
};
using Key=pair<int,int>; // floor then wall
map<Key,Strip> strips;
struct V {
    double x,z;
    double dot(V b) const {return x*b.x+z*b.z;}
};
V slope(const Tri &f) {
    float a=10.f*sqrtf(f.x*f.x+f.z*f.z);
    return {a*sn(f.ang),a*cs(f.ang)};
}

// Relax the upper-probe check. An isolated light brush of a vertical
// wall finishes within .01 of its +50 offset. Horizontal truncation costs
// <1 per axis. Permit two units of wall push and two of height change
// on the last quarter, and test each wall half-plane independently.
bool possible(const Tri &w,int x,float h,int z) {
    double p=w.proj?-z:x;
    for(int i=0;i<3;i++) {
        double a=w.du[i],b=w.dh[i];
        double d=(w.h[i]-(double(h)+60))*a-(w.u[i]-p)*b;
        if ((w.pos?d:-d)>2.01*abs(a)+3.01*abs(b)+2) return false;
    }
    return h+62.01>=w.low && h+57.99<=w.high;
}

void rows(const Tri &w) {
    int lower=round(*min_element(w.u,w.u+3)), upper=round(*max_element(w.u,w.u+3));
    double nx=w.x,nz=w.z,offset=50.-w.o;
    const double norm=hypot(nx,nz);
    assert(abs(norm-1)<1.e-6);
    for(int p=lower-4;p<=upper+4;p++) {
        // Scan every integer floor column in this relaxed band.
        double r=w.proj?(offset+nz*p)/nx:(offset-nx*p)/nz;
        int m=round(r);
        for(int i=m-3;i<=m+3;i++) {
            int x=w.proj?i:p,z=w.proj?-p:i;
            if(!inrange(x,z)||abs(nx*x+nz*z-offset)>abs(nx)+abs(nz)+.01001) continue;
            for(auto f:grid[box(x,z)].f) {
                if(f->y<.94f || f->y>=.9998477f || f->id>=1782 || !f->contains(x,z)) continue;
                float h=f->floor(x,z);
                if(possible(w,x,h,z)) strips[{f->id,w.id}].add(x,h,z);
            }
        }
    }
}

// Sample the exact offset line every one unit of projected coordinate.
// These samples distinguish a long patch of road from a coarse overlap.
// Discard other nearby penetrating walls and ask the normal floor query to
// select this surface at its own height. No completeness claim for samples.
void samples(const Tri &w) {
    int lower=round(*min_element(w.u,w.u+3)), upper=round(*max_element(w.u,w.u+3));
    for(double p=lower+.5;p<upper;p++) {
        float x=w.proj?(50.-w.o+p*w.z)/w.x:p;
        float z=w.proj?-p:(50.-w.o-p*w.x)/w.z;
        if(!inrange(x,z))continue;
        const auto &g=grid[box(int(x),int(z))];
        if(find(g.w.begin(),g.w.end(),&w)==g.w.end())continue;
        for(auto f:g.f) {
            if(f->y<.94f || f->y>=.9998477f || f->id>=1782 || !f->contains(x,z))continue;
            float h=f->floor(x,z),selected;
            if(!w.inside(x,h+60,z)||floorAt(x,h,z,selected)!=f->id)continue;
            bool overlap=false;
            for(auto t:g.w) if(t!=&w) {
                for(auto [y,r]:{pair<float,float>{h+60,50},{h+30,24}}) {
                    if(y<t->low||y>t->high||!t->inside(x,y,z))continue;
                    if(abs(t->x*x+t->y*y+t->z*z+t->o)<=r) overlap=true;
                }
            }
            if(!overlap) strips.at({f->id,w.id}).sample++;
        }
    }
}

struct Hit {
    int yaw=0, turn=0;
    double uphill=0, inward=0;
};

// Test the quarter-turn facing trick on a single unchanging plane pair.
// If facing is incoming slide yaw -0x4000, sliding leaves facing alone.
// Check whether the reflected vector and a relative full-stick bin can
// reproduce the original incoming angle and a new reset to speed four.
// Require nonnegative forward stick so the result ignores old forwardVel.
Hit lockAngle(const Tri &f,const Tri &w) {
    V n={w.x,w.z}, t={w.z,-w.x},g=slope(f);
    if(t.dot({f.x,f.z})>0)t={-t.x,-t.z};
    if(abs(t.dot({f.x,f.z}))<.00001 || g.dot(n)>=.31) return {};
    Hit best;
    for(int b=0;b<4096;b++) {
        // Group identical post-reflection sine/cosine values together.
        float x0=4*sn(16*b),z0=4*cs(16*b);
        if(t.dot({x0,z0})<=0 || n.dot({x0,z0})<-.03)continue;
        // Only look for near-parallel repeats. A relaxed search window,
        // not an exclusion of other patterns.
        if(n.dot({x0,z0})>2.2)continue;
        float old=sqrtf(x0*x0+z0*z0);
        for(int a=-16384;a<=16384;a+=16) {
            if(cs(a)<0)continue;
            float x=x0+z0*sn(a)*.05f,z=z0-x*sn(a)*.05f;
            float v=sqrtf(x*x+z*z),loss=.98f+cs(a)*.02f;
            x=(x*old/v+float(g.x))*loss;
            z=(z*old/v+float(g.z))*loss;
            double uphill=t.dot({x,z}), inward=-n.dot({x,z});
            if(uphill<=best.uphill || inward<.02 || inward>2)continue;
            int u=angle(z,x);
            if((uint16_t(2*w.ang-u+32768)>>4)!=b)continue;
            int d=abs(int(s16(w.ang-(u-16384))));
            if(d>=0x2aaa && d<=0x5555)continue;
            if(sqrtf(x*x+z*z)*.9>=4.)continue;
            best={u,a,uphill,inward};
        }
    }
    return best;
}

// Keep the contact and the floor together continuously. Each slab covers
// a unit interval in the projected wall coordinate, and signed distance
// [49.4,50.02]. Enclose it in a horizontal rectangle, then check all
// integer lookup columns and both the lower and upper height bands.
struct Run {
    int start=0,end=0;
    double rise=0;
    int length() const { return end-start; }
};
static vector<const Tri*> roofs;

bool slab(const Tri &w,const Tri &f,int p) {
    double lo=1e10,hi=-1e10;
    for(double d:{49.4,50.02})for(double u:{double(p),double(p+1)}) {
        double coord=w.proj?(d-w.o+u*w.z)/w.x:(d-w.o-u*w.x)/w.z;
        lo=min(lo,coord-.0001);
        hi=max(hi,coord+.0001);
    }
    double xl=w.proj?lo:p,xh=w.proj?hi:p+1;
    double zl=w.proj?-p-1:lo,zh=w.proj?-p:hi;
    float yl=1.e8f,yh=-1.e8f;
    for(int x=int(xl);x<=int(xh);x++)for(int z=int(zl);z<=int(zh);z++) {
        if(!inrange(x,z)||!f.contains(x,z))return false;
        float h=f.floor(x,z),s;
        yl=min(yl,h);yh=max(yh,h);
        if(floorAt(x,h-2,z,s)!=f.id||floorAt(x,h+2,z,s)!=f.id)return false;
        for(auto r:roofs) {
            bool inside=true;
            for(int j=0;j<3;j++) {
                auto a=r->v[j],b=r->v[(j+1)%3];
                if((a.z-z)*(b.x-a.x)-(a.x-x)*(b.z-a.z)>0)inside=false;
            }
            if(inside && abs(r->floor(x,z)-h)<165)return false;
        }
        auto &walls=grid[box(x,z)].w;
        if(find(walls.begin(),walls.end(),&w)==walls.end())return false;
    }
    yl-=2.01f;yh+=2.01f;
    if(yl+60<w.low||yh+60>w.high)return false;
    for(int x=int(xl);x<=int(xh);x++)for(int z=int(zl);z<=int(zh);z++) {
        for(auto t:grid[box(x,z)].w)for(int probe:{30,60}) {
            if(t==&w&&probe==30)continue; // d >=49.4 > 24
            double radius=probe==30?24:50;
            double ymin=yl+probe,ymax=yh+probe;
            if(ymin>t->high||ymax<t->low)continue;
            // Interval in signed plane distance on this rectangle.
            double dl=t->o+min(t->x*xl,t->x*xh)+min(t->z*zl,t->z*zh)+min(t->y*ymin,t->y*ymax);
            double dh=t->o+max(t->x*xl,t->x*xh)+max(t->z*zl,t->z*zh)+max(t->y*ymin,t->y*ymax);
            if(t!=&w && (dl>radius+.01||dh< -radius-.01))continue;
            bool outside=false;
            for(int j=0;j<3;j++) {
                double a=t->pos?t->du[j]:-t->du[j], b=t->pos?t->dh[j]:-t->dh[j];
                double l=t->proj?-zh:xl, h=t->proj?-zl:xh;
                double a1=(t->h[j]-ymin)*a, a2=(t->h[j]-ymax)*a;
                double b1=(l-t->u[j])*b, b2=(h-t->u[j])*b;
                double dmin=min(a1,a2)+min(b1,b2);
                double dmax=max(a1,a2)+max(b1,b2);
                // Margin covers rounded wall edge arithmetic.
                if(t==&w&&dmax>=2)return false;
                if(dmin>2)outside=true;
            }
            if(t!=&w&&!outside)return false;
        }
    }
    return true;
}
Run longest(const Tri &w,const Tri &f) {
    int lower=round(*min_element(w.u,w.u+3)), upper=round(*max_element(w.u,w.u+3));
    Run best;
    int first=lower;
    for(int j=lower;j<upper;j++) {
        if(!slab(w,f,j)) { first=j+1;continue; }
        if(j+1-first>best.length())best={first,j+1,0};
    }
    double scale=abs(w.proj?w.x:w.z);
    best.rise=best.length()*abs(double(w.z)*f.x-double(w.x)*f.z)/(scale*f.y);
    return best;
}

// From the end of wall 1050, give the last movement 4.51 units of
// positive Z, then use an upper envelope of the ordinary slide recurrence.
void coast(const char *boxes) {
    auto &w=ts[1050];
    double end=max({w.v[0].z,w.v[1].z,w.v[2].z});
    assert(w.proj&&w.z<0&&end==-2810);
    for(int i:{1583,1584,1541,1220})assert(slope(ts[i]).z<-.992);
    // |v| <= 4.5, |steering coefficient| <= .05001 and the
    // normalization and arithmetic allowances used in ClimbLimit.
    double k=.05001;
    double margin=4.5*(k+k*k)*1.002+.002*4.5+.001;
    assert(margin<.25);
    assert((4.5+.25-.992)*1.001<4.5-.7);
    double z=end+4.51;
    for(int n=1;n<=6;n++)z+=max(0.,4.5-.7*n)+.01;
    assert(4.5-.7*7<0);
    ifstream in(boxes);
    string line;
    getline(in,line);
    double first=0,xmax=0;
    int cells=0;
    while(getline(in,line)) {
        replace(line.begin(),line.end(),',',' ');
        istringstream row(line);
        int f,x,l;
        double lo,hi,y,z0,z1;
        if(!(row>>f>>x>>l>>lo>>hi>>y>>z0>>z1))continue;
        assert(f==1541||f==1220);cells++;
        first=min(first,z0);xmax=max(xmax,hi);
    }
    assert(cells==15&&z<first);
    cout<<"1050 coast last wall Z "<<end<<" positive travel "<<z-end<<" Z limit "<<z
        <<" first of "<<cells<<" landing cells "<<first<<" max X "<<xmax<<"\n";
}

// For each reported example ask which camera-to-slide offsets allow
// this exact yaw to repeat. Vary the stick even within a single run.
void joystick(const Tri &f,const Tri &w,const Hit &hit) {
    static vector<int> angles;
    if(angles.empty()) {
        set<int> raw;
        auto axis=[](int v)->float {return v<=-8?v+6:v>=8?v-6:0;};
        for(int i=-128;i<=127;i++)for(int j=-128;j<=127;j++) {
            float x=axis(i),y=axis(j),r=sqrtf(x*x+y*y);
            if(r<64)continue;
            x*=64.f/r;y*=64.f/r;
            raw.insert(angle(-y,x));
        }
        angles.assign(raw.begin(),raw.end());
    }
    int out=s16(2*w.ang-hit.yaw+32768);
    float x0=4*sn(out),z0=4*cs(out),v=sqrtf(x0*x0+z0*z0);
    V g=slope(f);
    bitset<65536> flags;
    int n=0;
    double lo=1e6;
    for(int a=-16384;a<=16384;a+=16) {
        if(cs(a)<0)continue;
        float x=x0+z0*sn(a)*.05f,z=z0-x*sn(a)*.05f;
        float r=sqrtf(x*x+z*z),loss=.98f+cs(a)*.02f;
        x=(x*v/r+float(g.x))*loss;
        z=(z*v/r+float(g.z))*loss;
        double inward=-(double(x)*w.x+double(z)*w.z);
        if(angle(z,x)!=hit.yaw||inward<.02||inward>2||sqrtf(x*x+z*z)*.9>=4.)continue;
        double tang=abs(double(x)*w.z-double(z)*w.x);
        lo=min(lo,tang);
        ++n;
        if(flags.all())continue;
        for(int rel=a;rel<a+16;rel++)for(int pad:angles)flags.set(uint16_t(rel-pad));
    }
    assert(n>0);
    cout<<"stick "<<f.id<<" "<<w.id<<" yaw "<<hit.yaw<<" facing "<<s16(hit.yaw-16384)
        <<" bins "<<n<<" offsets "<<flags.count()<<" min tangent "<<lo<<"\n";
}

void compare() {
    // Compare locations only, without simulating any course entry.
    auto point=[](int floor,int wall,double a) {
        const auto &w=ts[wall];
        double x=w.proj?(50.-w.o-w.z*a)/w.x:a;
        double z=w.proj?a:(50.-w.o-w.x*a)/w.z;
        float h=ts[floor].floor(int(x),int(z));
        cout<<"location "<<floor<<" "<<wall<<" X "<<x<<" Y "<<h<<" Z "<<z<<"\n";
    };
    for(double x:{674.,777.})point(1504,1034,x);
    for(double z:{-5614.,-5461.})point(1510,1037,z);
    for(double z:{-3293.,-3121.20947265625,-2811.})point(1584,1050,z);
    for(double x:{-5837.,-5742.})point(982,768,x);
    for(double x:{-2755.,2672.})point(853,817,x);
}

int main(int argc,char**argv) {
    assert(argc==2);
    init();
    int walls=0,vertical=0,bands=0;
    for(auto &s:ts)if(s.id) {
        if(s.y>=.94f&&s.y<.9998477f&&s.id<1782)bands++;
        if(s.y<-.01f)roofs.push_back(&s);
        if(abs(s.y)<=.01) {
            walls++;
            if(s.y==0) {vertical++;rows(s);}
            else assert(s.id==883);
        }
    }
    for(auto &s:ts)if(s.id&&s.y==0)samples(s);
    cout<<fixed<<setprecision(5);
    cout<<"walls "<<walls<<" vertical "<<vertical<<" slope faces "<<bands<<" relaxed pairs "<<strips.size()<<"\n";
    cout<<"floor wall xMin xMax zMin zMax yMin yMax columns samples outward uphillCost angleRepeat(yaw turn tangent inward)\n";
    int out=0,hits=0,pairs=0,outs=0,locks=0;
    map<Key,Hit> repeat;
    for(auto &[key,s]:strips) {
        auto &f=ts[key.first], &w=ts[key.second];
        V g=slope(f);
        auto hit=lockAngle(f,w);
        repeat[key]=hit;
        double ng=g.dot({w.x,w.z});
        out+=ng>=.31;
        hits+=hit.uphill>0;
        if(s.sample) {
            pairs++;outs+=ng>=.31;locks+=hit.uphill>0;
        }
        cout<<f.id<<" "<<w.id<<" "<<s.xmin<<" "<<s.xmax<<" "<<s.zmin<<" "<<s.zmax<<" "
            <<s.ymin<<" "<<s.ymax<<" "<<s.count<<" "<<s.sample<<" "<<ng<<" "<<abs(g.dot({w.z,-w.x}))<<" ";
        if(ng>=.31) cout<<"away";
        else if(hit.uphill>0) cout<<hit.yaw<<" "<<hit.turn<<" "<<hit.uphill<<" "<<hit.inward;
        else cout<<"open";
        cout<<"\n";
    }
    cout<<"Continuous geometry with repeating angle candidates\n";
    cout<<"floor wall projection start end length planeRise\n";
    int longRuns=0,runs=0;
    for(auto &[key,s]:strips) {
        if(!s.sample)continue;
        auto &f=ts[key.first], &w=ts[key.second];
        auto hit=repeat.at(key);
        if(hit.uphill<=0)continue;
        auto run=longest(w,f);
        if(!run.length())continue;
        ++runs;
        if(run.length()>=100)longRuns++;
        cout<<"strip "<<f.id<<" "<<w.id<<" "<<(w.proj?"-Z":"X")<<" ";
        cout<<run.start<<" "<<run.end<<" "<<run.length()<<" "<<run.rise<<"\n";
    }
    cout<<"continuous tests with at least 1 / 100 projected units "<<runs<<" "<<longRuns<<"\n";
    compare();
    for(auto &k:vector<Key>{{853,817},{806,790},{1504,1034},{1510,1037},{1584,1050},{982,768},
                               {1220,1689},{1541,1662},{1408,785},{1516,1041}})
        joystick(ts[k.first],ts[k.second],repeat.at(k));
    coast(argv[1]);
    cout<<"relaxed pairs "<<strips.size()<<" away "<<out<<" repeat "<<hits<<"\n";
    cout<<"pairs with offset samples "<<pairs<<" away "<<outs<<" repeat "<<locks<<"\n";
}
