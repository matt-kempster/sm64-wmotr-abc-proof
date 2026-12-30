// Sensitivity experiment. Change only read_surface_data's (f32)(1.0/mag)
// to truncation toward zero. All other arithmetic still rounds to nearest.
// Run inside build/lift41cast, separate from the original surfaces export.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use assertions and ordinary IEEE arithmetic"
#endif
#include "../late-1042/search/motion.h"

namespace cast41 {
static_assert(numeric_limits<double>::is_iec559 && sizeof(double)==8);
static_assert(numeric_limits<float>::is_iec559 && sizeof(float)==4);
uint32_t raw(float f){uint32_t b;memcpy(&b,&f,sizeof b);return b;}
bool same(float a,float b){return raw(a)==raw(b);}
struct Plane {
    float x,y,z,o;
    float at(int a,int b) const {return -(x*a+z*b+o)/y;}
    int kind() const {return y>.01?1:(y<-.01?-1:0);}
    int yaw() const {return angle(z,x);}
};
using V=array<Pt,3>;
struct Calc {float len,recip;Plane p;};
Calc rebuild(const V& v,bool truncate){
    auto [p,q,r]=v;
    auto sub=[](Pt a,Pt b){return Pt{a.x-b.x,a.y-b.y,a.z-b.z};};
    auto a=sub(q,p),b=sub(r,q);
    // All PSS coordinates fit this bound. Hence each signed product
    // and subtraction fits the specified s32 intermediate.
    for(auto u:v)assert(abs(u.x)<=10034&&abs(u.y)<=10034&&abs(u.z)<=10034);
    float x=a.y*b.z-a.z*b.y,y=a.z*b.x-a.x*b.z,z=a.x*b.y-a.y*b.x;
    float mag=sqrtf(x*x+y*y+z*z);
    assert(mag>=.0001);
    double d=1.0/double(mag);
    float k=float(d);
    if(truncate){
        // d is positive normal. Its greatest binary32 lower bound
        // is either the nearest result or its immediate predecessor.
        if(double(k)>d)k=nextafterf(k,0.f);
        assert(k>0&&double(k)<=d&&d<double(nextafterf(k,INFINITY)));
    }
    x*=k;y*=k;z*=k;
    return {mag,k,{x,y,z,-(x*p.x+y*p.y+z*p.z)}};
}
int diff(Plane a,Plane b){
    return (!same(a.x,b.x))|(!same(a.y,b.y)<<1)|(!same(a.z,b.z)<<2)|(!same(a.o,b.o)<<3);
}
struct Record {Plane ref,ordinary,toward;};
Record faces[2048];
bool found[2048];
void geometry(const char* input){
    assert(filesystem::current_path().filename()=="lift41cast");
    ifstream f(input);assert(f);
    ofstream out("surfaces"),details("planes.csv");
    assert(out&&details);
    out<<setprecision(numeric_limits<float>::max_digits10);
    details<<"id,baseline_mask,cast_mask,mag,near_recip,trunc_recip,near_x,near_y,near_z,near_o,trunc_x,trunc_y,trunc_z,trunc_o,near_yaw,trunc_yaw\n"
        <<setprecision(numeric_limits<float>::max_digits10);
    int id,n=0,bad=0,changed=0,recips=0,normals=0,origins=0,classes=0,angles=0,proj=0,bounces=0;
    while(f>>id){
        assert(id>0&&id<2048&&!found[id]);found[id]=true;
        auto &g=faces[id];
        auto &p=g.ref;
        V vertices;
        assert(f>>p.x>>p.y>>p.z>>p.o);
        for(auto &v:vertices)assert(f>>v.x>>v.y>>v.z);
        Calc near=rebuild(vertices,false),chop=rebuild(vertices,true);
        Plane a=g.ordinary=near.p,b=g.toward=chop.p;
        int base=diff(a,p),mask=diff(a,b);
        n++;bad+=base!=0;
        recips+=!same(near.recip,chop.recip);
        changed+=mask!=0;normals+=(mask&7)!=0;origins+=(mask&8)!=0;
        classes+=a.kind()!=b.kind();
        angles+=a.yaw()!=b.yaw();
        proj+=(fabs(a.x)>.707)!=(fabs(b.x)>.707);
        bounces+=(a.y>=.9848077f)!=(b.y>=.9848077f);
        if(base)cerr<<"reference mismatch "<<id<<" mask "<<base<<'\n';
        out<<id<<' '<<b.x<<' '<<b.y<<' '<<b.z<<' '<<b.o;
        for(auto v:vertices)out<<' '<<v.x<<' '<<v.y<<' '<<v.z;
        out<<'\n';
        details<<id<<','<<base<<','<<mask<<','<<near.len<<','<<near.recip<<','<<chop.recip<<','
            <<a.x<<','<<a.y<<','<<a.z<<','<<a.o<<','<<b.x<<','<<b.y<<','<<b.z<<','<<b.o
            <<','<<a.yaw()<<','<<b.yaw()<<'\n';
    }
    assert(f.eof()&&n==1126);
    out.close();details.close();assert(out&&details);
    cout<<"faces "<<n<<" reference mismatches "<<bad<<" changed reciprocals "<<recips
        <<" changed planes "<<changed<<" normals "<<normals<<" origins "<<origins
        <<" class flips "<<classes<<" yaw changes "<<angles<<" projection flips "<<proj
        <<" bounce threshold flips "<<bounces<<'\n';
    assert(!bad);
}
// Isolate the 982 downhill addition, before lossFactor, on equal inputs.
// This does not assume the route reaches those inputs on another platform.
void charge(){
    const Plane a=faces[982].ordinary,b=faces[982].toward;
    assert(a.yaw()==-102&&b.yaw()==-102);
    for(Plane p:{a,b})assert(p.at(-5742,-1828)==-3925.2431640625f);
    for(Plane p:{faces[768].ordinary,faces[768].toward})
        assert(p.x==0 && p.y==0 && p.z*(-1828.f)+p.o==50.f);
    auto accel=[](Plane p){return 10.f*sqrtf(p.x*p.x+p.z*p.z);};
    float u=accel(a)*cs(a.yaw()),v=accel(b)*cs(b.yaw());
    long long count=0,different=0;
    float biggest=0,example=0;
    for(uint32_t i=raw(32.f);i<=raw(401.f);i++){
        float s;memcpy(&s,&i,sizeof s);
        float delta=fabsf((s+u)-(s+v));
        if(delta>biggest)biggest=delta,example=s;
        different+=delta!=0;
        count++;
    }
    cout<<setprecision(12)<<"982 Z additions "<<u<<' '<<v<<" differ on "<<different
        <<" of "<<count<<" max "<<biggest<<" first at "<<example<<'\n';
}
struct Point {int id,age;float x,z,s;int yaw;};
void checkPoints(const char* src,const char* log){
    ifstream in(src);string row;assert(in&&getline(in,row));
    vector<Point> targets;
    while(getline(in,row)){
        Point p;float y;
        assert(sscanf(row.c_str(),"%d,%d,%f,%f,%f,%f,%d",&p.id,&p.age,&p.x,&y,&p.z,&p.s,&p.yaw)==7);
        targets.push_back(p);
    }
    assert(targets.size()==18);
    const Point jp{1601,2,4573.7958984375f,5935.4306640625f,305.363311767578125f,32573};
    targets.push_back(jp);
    ifstream extra(log);assert(extra);int group=0;
    while(getline(extra,row)){
        if(row.rfind("trials ",0)==0){group++;continue;}
        Point g;
        if(group!=1||sscanf(row.c_str(),"contact %d %d %f %f %f %d",&g.id,&g.age,&g.x,&g.z,&g.s,&g.yaw)!=6||g.id!=1601)continue;
        if(g.x==jp.x&&g.z==jp.z&&g.s==jp.s&&g.yaw==jp.yaw&&g.age==jp.age)continue;
        targets.push_back(g);
    }
    assert(targets.size()==41);
    // Rebuild the spatial partitions and check that all stored decimal
    // coefficients read back into the exact binary32 pattern produced above.
    init();
    for(int i=0;i<2048;i++)if(found[i]){
        auto t=ts[i];
        assert(t.id==i&&diff(Plane{t.x,t.y,t.z,t.o},faces[i].toward)==0);
    }
    ofstream centers("centers.csv");assert(centers);
    centers<<"id,floor,age,x,z,speed,yaw,near_y,trunc_y,delta,trunc_selected\n"
           <<setprecision(numeric_limits<float>::max_digits10);
    int changed=0,k=0;float worst=0;
    for(auto p:targets){
        auto [id,age,x,z,s,yaw]=p;
        float before=faces[id].ordinary.at(x,z),after=ts[id].floor(x,z),h;
        int selected=floorAt(x,after,z,h);
        centers<<++k<<','<<id<<','<<age<<','<<x<<','<<z<<','<<s<<','<<yaw<<','
               <<before<<','<<after<<','<<after-before<<','<<selected<<'\n';
        assert(selected==id&&same(h,after));
        changed+=!same(before,after);worst=max(worst,abs(after-before));
    }
    centers.close();assert(centers);
    cout<<"centers moved "<<changed<<" max |delta| "<<setprecision(12)<<worst<<'\n';
    for(int id:{1541,1601,1602,1606})cout<<"face "<<id<<" mask "<<diff(faces[id].ordinary,faces[id].toward)<<'\n';
}
}
int main(int argc,char**argv){
    assert(argc==4&&fegetround()==FE_TONEAREST);
    cast41::geometry(argv[1]);
    cast41::checkPoints(argv[2],argv[3]);
    cast41::charge();
}
