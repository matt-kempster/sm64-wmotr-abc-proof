// Normal-entry PSS controller traces, local quarter-step checks.
// One process for each static collision table. See cast_routes.md.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "requires ordinary binary32 and assertions"
#endif
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

namespace routes {
struct State {
    string label;
    int i,act,f;
    float x,y,z,s;
    int a;
    float h,vx,vy,vz;
    int sa;
    float sx,sz;
    int aim;
    float mag;
};
struct Step {
    int start,face;
    float x,y,z,h;
    int result;
};
struct Path{
    Step path[4]; int n=0;
};
void poll(State &p){
    wall(p.x,p.y+60,p.z,50,0);
    wall(p.x,p.y+30,p.z,24,0);
    p.f=floorAt(p.x,p.y,p.z,p.h);
    assert(p.f);
}
Path ground(State &p){
    Path seq;
    for(int q=1;q<=4;q++){
        float x=p.x+ts[p.f].y*(p.vx*.25f),z=p.z+ts[p.f].y*(p.vz*.25f);
        wall(x,p.y+30,z,24,q);wall(x,p.y+60,z,50,q);
        float h=0;
        int f=floorAt(x,p.y,z,h);
        bool leave=f && p.y>h+100.f;
        bool blocked=!f || (leave?p.y:h)+160.f>=ceiling(x,z,h);
        seq.path[seq.n++]={p.f,f,x,p.y,z,h,blocked?-1:int(leave)};
        if(blocked)break;
        p.x=x;p.z=z;p.f=f;p.h=h;
        if(leave)break;
        p.y=h;
    }
    return seq;
}
bool same(const State &a,const State &b){
    return tie(a.x,a.y,a.z,a.f,a.h)==tie(b.x,b.y,b.z,b.f,b.h);
}
void local(const vector<State>& rows,const string& base){
    ofstream o(base+".quarters");assert(o);
    o<<setprecision(9);
    for(size_t i=1;i<rows.size();i++){
        auto p=rows[i-1];auto &r=rows[i];
        if(p.label!=r.label)continue;
        if(p.act&0x800 || r.vy!=0 || r.s==0)continue;
        if((r.act&0x800)&&r.act!=0x0100088c&&r.act!=0x0300088e)continue;
        if(!(r.act&0x800)&&!(r.act&0x400))continue;
        poll(p);
        p.vx=r.vx;p.vz=r.vz;
        if(p.act==0x0400044a&&abs(p.s)>1.f&&
           (r.act==0x0400044a||r.act==0x0100088c)){
            float s=p.s+(p.s<0?1.f:-1.f);
            p.vx=s*sn(p.a);p.vz=s*cs(p.a);
        }
        auto seq=ground(p);
        bool air=r.act&0x800;
        bool ok=same(p,r) && seq.path[seq.n-1].result==int(air);
        for(int j=0;j<seq.n;j++){
            auto &u=seq.path[j];
            o<<r.label<<' '<<r.i<<' '<<j+1<<' '<<ok<<' '<<u.result<<' '<<u.start<<' '<<u.face
             <<' '<<u.x<<' '<<u.y<<' '<<u.z<<' '<<u.h<<' '<<u.y-(u.h+100.f)<<' '<<r.s<<'\n';
        }
    }
}

float norm(float x,float z){return sqrtf(x*x+z*z);}
void slide(State &p,int aim,float strength){
    int d=s16(aim-p.sa);
    float forward=cs(d),side=sn(d),mag=strength/32.f;
    if(forward<0&&p.s>=0)forward*=.5f+.5f*p.s/100.f;
    float loss=mag*forward*.02f+.98f;
    float old=norm(p.sx,p.sz);
    p.sx+=p.sz*mag*side*.05f;
    p.sz-=p.sx*mag*side*.05f;
    float fresh=norm(p.sx,p.sz);
    assert(old>0&&fresh>0);
    p.sx=p.sx*old/fresh;p.sz=p.sz*old/fresh;
    auto &t=ts[p.f];
    float accel=10.f*norm(t.x,t.z);
    p.sx=(p.sx+accel*sn(t.ang))*loss;
    p.sz=(p.sz+accel*cs(t.ang))*loss;
    p.sa=angle(p.sz,p.sx);
    d=s16(p.a-p.sa);
    if(d>0&&d<=0x4000)d=max(0,d-512);
    else if(d<0&&d>-0x4000)d=min(0,d+512);
    else if(d>0x4000&&d<0x8000)d=min(0x8000,d+512);
    else if(d>-0x8000&&d< -0x4000)d=max(-0x8000,d-512);
    p.a=s16(p.sa+d);
    p.vx=p.sx;p.vz=p.sz;p.vy=0;
    p.s=norm(p.vx,p.vz);
    if(p.s>100){p.sx=p.sx*100.f/p.s;p.sz=p.sz*100.f/p.s;}
    if(abs(d)>0x4000)p.s=-p.s;
}
void fall(State &p,int aim,float strength){
    int d=s16(aim-p.a);
    float mag=strength/32.f;
    assert(p.s< -32&&p.vy==0);
    p.s+=.35f;
    p.s+=mag*cs(d)*1.5f;
    p.s+=2.f;
    float side=mag*sn(d)*10.f;
    p.vx=p.sx=p.s*sn(p.a)+side*sn(p.a+0x4000);
    p.vz=p.sz=p.s*cs(p.a)+side*cs(p.a+0x4000);
    for(int q=1;q<=4;q++){
        p.x+=p.vx*.25f;p.z+=p.vz*.25f;
        int upper=wall(p.x,p.y+150,p.z,50,q);
        int lower=wall(p.x,p.y+30,p.z,50,q);
        p.f=floorAt(p.x,p.y,p.z,p.h);
        assert(p.f&&p.y+160.f<ceiling(p.x,p.z,p.h));
        if(p.y<=p.h){
            assert(p.f==982&&ceiling(p.x,p.z,p.h)-p.h>160.f);
            p.y=p.h;p.vy=-4;
            return;
        }
        assert(!lower||upper);
        assert(!upper||abs(int(s16(ts[upper].ang-p.a)))<=0x6000);
    }
    assert(false);
}
void train(const vector<State>& rows,const string& base){
    ofstream o(base+".cycles");assert(o);
    o<<setprecision(9);
    auto first=find_if(rows.begin(),rows.end(),[](auto r){return r.label=="east"&&r.i==917;});
    assert(first!=rows.end());
    State p=*first;
    for(auto r=first+1;r->i<=3584;r++){
        p.i=r->i;
        assert(r->label=="east");
        poll(p);
        if(r->i%2==0){
            assert(p.f==982&&abs(int(s16(ts[p.f].ang-p.a)))>=0x4000);
            slide(p,r->aim,r->mag);
            auto path=ground(p);
            assert(path.path[path.n-1].result==1&&!live(p.f));
        }else{
            fall(p,r->aim,r->mag);
        }
        bool ok=same(p,*r)&&tie(p.s,p.vx,p.vy,p.vz,p.a,p.sa,p.sx,p.sz)==
              tie(r->s,r->vx,r->vy,r->vz,r->a,r->sa,r->sx,r->sz);

        o<<r->i<<' '<<ok<<' '<<p.x<<' '<<p.y<<' '<<p.z<<' '<<p.vx<<' '<<p.vz<<' '<<p.s<<' '<<p.a<<' '<<p.sa<<'\n';
    }
}

// Compare all 65,536 raw sticks on a single slide update. Keep the camera,
// action and incoming state of the actual landing fixed. Switch the four
// plane coefficients with fixed vertices, partitions and threshold classes.
struct Stick {int x,y,yaw;float mag;};
vector<Stick> sticks(){
    vector<Stick> v;
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        auto center=[](int n){return n<-7?n+6:n>7?n-6:0;};
        float x=center(i),y=center(j),m=norm(x,y);
        if(m>64.f){x*=64.f/m;y*=64.f/m;m=64.f;}
        v.push_back({i,j,angle(-y,x),(m/64.f)*(m/64.f)*32.f});
    }
    return v;
}
struct Result {int q,end,code;float margin,speed;};
struct Trial {State p;int camera;int id;};
Result simulate(State p,int camera,const Stick& s){
    slide(p,s.mag?camera+s.yaw:p.a,s.mag);
    Path path=ground(p);
    float minGap=INFINITY;
    for(int i=0;i<path.n;i++){
        auto &r=path.path[i];
        if(r.result<0)continue;
        float m=r.y-(r.h+100.f);
        if(abs(m)<abs(minGap))minGap=m;
    }
    auto &r=path.path[path.n-1];
    return {path.n,r.face,r.result,minGap,p.s};
}
void branch(const vector<State>& rows,const string& dir,const string& alternate){
    ifstream table(alternate);
    struct Plane {float x,y,z,o;};
    vector<pair<int,Plane>> changes;
    int id,n=0;Plane f;
    while(table>>id>>f.x>>f.y>>f.z>>f.o){
        auto &t=ts[id];
        assert(t.id==id&&((t.y>.01)==(f.y>.01))&&((t.y<-.01)==(f.y<-.01)));
        assert(t.proj==(abs(f.x)>.707)&&t.pos==((t.proj?f.x:f.z)>0));
        if(t.y>=-.01f)assert(t.ang==angle(f.z,f.x));
        for(auto v:t.v){int x,y,z;table>>x>>y>>z;assert(x==v.x&&y==v.y&&z==v.z);}
        if(tie(t.x,t.y,t.z,t.o)!=tie(f.x,f.y,f.z,f.o))changes.push_back({id,f});
        n++;
    }
    assert(n==1126);
    auto flip=[&](){
        for(auto &[i,c]:changes){
            auto &t=ts[i];
            swap(c.x,t.x);swap(c.y,t.y);swap(c.z,t.z);swap(c.o,t.o);
        }
    };
    ifstream land(dir+"/landings");assert(land);
    vector<Trial> trials;
    int start,x,y,first,split,last,rel,cam;
    State p{};
    p.label="arch";
    while(land>>start>>x>>y>>first>>split>>last>>rel>>p.i>>p.f>>p.x>>p.y>>p.z>>p.s>>p.a
         >>p.h>>p.sa>>p.sx>>p.sz>>cam){
        assert(p.f==985||p.f==977||p.f==984);
        if(none_of(trials.begin(),trials.end(),[&](const Trial&t){
            auto &s=t.p;
            return t.camera==cam&&same(p,s)&&tie(p.a,p.sa,p.s,p.sx,p.sz)==tie(s.a,s.sa,s.s,s.sx,s.sz);
        }))trials.push_back({p,cam,int(trials.size())+1});
    }
    assert(land.eof());
    auto pads=sticks();
    ifstream joysticks(dir+"/charge");assert(joysticks);
    for(size_t j=0;j+1<rows.size();j++){
        auto p=rows[j];auto next=rows[j+1];
        if(p.label!="east"||p.i<917||p.i>3583||p.i%2==0)continue;
        assert(p.f==982&&p.act==0x04000471);
        int i,x,y;joysticks>>i>>x>>y;assert(i==p.i+1);
        auto a=pads.at((x+128)*256+y+128);
        assert(a.mag==next.mag&&a.mag>0);
        trials.push_back({p,s16(next.aim-a.yaw),p.i});
    }
    ofstream out(dir+"/stick.csv");
    out<<"trace,id,start,support,cam,leave_near,leave_chop,changed_action,changed_quarter,changed_floor,nearest,alternate,raw_x,raw_y\n";
    out<<setprecision(10);
    vector<Result> original(pads.size());
    for(auto &t:trials){
        auto u=t.p;poll(u);
        assert(u.f==t.p.f);
        int near=0,chop=0,act=0,q=0,face=0;
        float margin=INFINITY,delta=0;
        int x=0,y=0;
        for(int j=0;j<int(pads.size());j++){
            auto a=original[j]=simulate(u,t.camera,pads[j]);
            near+=a.code==1;
        }
        flip();
        u=t.p;poll(u);
        assert(u.f==t.p.f);
        for(int j=0;j<int(pads.size());j++){
            auto a=original[j],b=simulate(u,t.camera,pads[j]);
            chop+=b.code==1;
            act+=a.code!=b.code;q+=a.q!=b.q;face+=a.end!=b.end;
            if(a.code!=b.code&&act<=3)
                cerr<<t.p.label<<' '<<t.id<<' '<<pads[j].x<<' '<<pads[j].y<<' '<<a.code<<" => "<<b.code<<" q "<<a.q<<' '<<b.q<<'\n';
            if(abs(a.margin)<abs(margin)){
                margin=a.margin;delta=b.margin;x=pads[j].x;y=pads[j].y;
            }
        }
        flip();
        out<<t.p.label<<','<<t.id<<','<<t.p.i<<','<<t.p.f<<','<<t.camera<<','<<near<<','<<chop<<','
           <<act<<','<<q<<','<<face<<','<<margin<<','<<delta<<','<<x<<','<<y<<'\n';
        if(t.id%50==0)out.flush();
    }
}
}
int main(int argc,char** argv){
    assert(argc==3||argc==5);init();indexCeilings();
    vector<routes::State> rows;
    ifstream in(argv[1]);routes::State p;
    while(in>>p.label>>p.i>>p.act>>p.f>>p.x>>p.y>>p.z>>p.s>>p.a>>p.h>>p.vx>>p.vy>>p.vz
            >>p.sa>>p.sx>>p.sz>>p.aim>>p.mag)rows.push_back(p);
    assert(in.eof()&&rows.size()==3656+2157+3762+3741);
    if(argc==5){routes::branch(rows,argv[3],argv[4]);return 0;}
    routes::local(rows,argv[2]);
    routes::train(rows,argv[2]);
}
