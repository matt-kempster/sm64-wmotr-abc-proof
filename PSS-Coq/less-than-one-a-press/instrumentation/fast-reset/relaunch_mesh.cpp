// PSS static launch survey. Seeded positions, ideal full forward stick.
// Every row is conditional: no preceding flight or controller access is assumed.
#include "../late-1042/search/motion.h"

bool live(int id) { return id&&id!=1652&&id!=1653; }

// Surface insertion order, then lowest first vertex. Floors and walls
// use the existing static calculator in motion.h.
vector<Tri*> roofs[dim*dim];
void indexCeilings(){
    for(auto &t:ts)if(t.y<-.01f){
        int x0=8191,z0=8191,x1=-8192,z1=-8192;
        for(auto v:t.v){
            x0=min(x0,v.x);z0=min(z0,v.z);
            x1=max(x1,v.x);z1=max(z1,v.z);
        }
        for(int i=max(0,cell(x0));i<=min(dim-1,cell(x1));++i)
            for(int j=max(0,cell(z0));j<=min(dim-1,cell(z1));++j)
                roofs[i+dim*j].push_back(&t);
    }
    for(auto &r:roofs)stable_sort(r.begin(),r.end(),[](auto a,auto b){return a->v[0].y<b->v[0].y;});
}
float ceiling(int x,int z,float h){
    int y=h+80.f;
    for(auto t:roofs[box(x,z)]){
        bool in=true;
        for(int i=0;i<3;++i){
            auto a=t->v[i],b=t->v[(i+1)%3];
            if((a.z-z)*(b.x-a.x)>(a.x-x)*(b.z-a.z)){in=false;break;}
        }
        if(!in)continue;
        float top=t->floor(x,z);
        if(y<=top+78.f)return top;
    }
    return 20000;
}

struct Touch {
    int q,r,id;
};
struct Contacts {
    int size=0;
    Touch hits[72];
    bool pair=false,t11=false;
    int opposedA=0,opposedB=0;
    void touch(int q,float radius,int id,float,float,float){
        int r=radius;
        if(q&&size&&hits[size-1].q==q&&hits[size-1].r==r){
            pair=true;
            for(int i=size-1;i>=0&&hits[i].q==q&&hits[i].r==r;--i){
                auto &a=ts[hits[i].id];auto &b=ts[id];
                if(a.x*b.x+a.z*b.z<-.9f){
                    opposedA=a.id;opposedB=b.id;
                }
                if(a.id==903&&b.id==1034)t11=true;
            }
        }
        assert(size<72);
        hits[size++]={q,r,id};
    }
    string list(bool grouped=false) const {
        ostringstream s;
        for(int j=0;j<size;++j){
            if(j)s<<';';
            auto p=hits[j];
            if(grouped)s<<p.q<<'/'<<p.r<<'/';
            s<<p.id;
        }
        return s.str();
    }
};

struct Entry {
    M input;
    bool airClear;
    Contacts prior;
    float x,z;
};
struct Exit {
    M end;
    float h;
    int q,edge;
    float preX,preY,preZ;
};

// 'source' must be the selected floor at the actual integer query,
// and stay selected following the upper then lower geometry passes.
// airClear is a diagnostic for a putative incoming air quarter.
bool startPoint(int source,float x,float z,Entry &p){
    auto &t=ts[source];
    if(!inrange(x,z)||!t.contains(int(x),int(z)))return false;
    float y=t.floor(x,z), h;
    if(floorAt(x,y,z,h)!=source||y+160.f>=ceiling(x,z,h))return false;
    p.input={x,y,z,0,0,source};
    p.prior.size=0;
    float a=x,b=z;
    wall(a,y+150,b,50,0);wall(a,y+30,b,50,0);
    p.airClear=(a==x&&b==z);
    wall(x,y+60,z,50,0,p.prior);wall(x,y+30,z,24,0,p.prior);
    if(x!=p.input.x||z!=p.input.z||floorAt(x,y,z,h)!=source||y!=h||y+160.f>=ceiling(x,z,h))return false;
    p.x=x;p.z=z;
    return true;
}

// First grounded slide with forward speed positive and the velocity
// initially aligned with the facing. Stick along slideYaw (rel=0).
struct Motion {float vx,vz,s;int yaw;};
Motion forward(const Tri &t,float speed,int yaw){
    float vx=sn(yaw)*speed,vz=cs(yaw)*speed;
    float mag=sqrtf(vx*vx+vz*vz);
    bool finish=t.id>=1782;
    float accel=(finish?8.f:10.f)*sqrtf(t.x*t.x+t.z*t.z);
    float loss=(finish?.96f:.98f)+.02f;
    vx=(vx*mag/mag+accel*sn(t.ang))*loss;
    vz=(vz*mag/mag+accel*cs(t.ang))*loss;
    float s=sqrtf(vx*vx+vz*vz);
    int a=angle(vz,vx);
    // If facing lags the new slide direction by more than 512,
    // approach the latter by 512. Forward speed stays positive here.
    int d=s16(a-yaw);
    assert(abs(d)<0x4000);
    return {vx,vz,s,s16(yaw+clamp(d,-512,512))};
}

bool roll(const Entry &p,Motion m,Contacts &c,Exit &r){
    float x=p.x,y=p.input.y,z=p.z;
    int f=p.input.f;
    c.size=p.prior.size;
    copy_n(p.prior.hits,c.size,c.hits);
    c.pair=c.t11=false;
    for(int q=1;q<=4;++q){
        float u=x+ts[f].y*(m.vx*.25f),v=z+ts[f].y*(m.vz*.25f);
        wall(u,y+30,v,24,q,c);wall(u,y+60,v,50,q,c);
        float h;
        int j=floorAt(u,y,v,h);
        if(!j)return false;
        bool left=y>h+100.f;
        if((left?y:h)+160.f>=ceiling(u,v,h))return false;
        if(left){
            r={{u,y,v,m.s,m.yaw,j},h,q,f,x,y,z};
            return true;
        }
        x=u;y=h;z=v;f=j;
    }
    return false;
}

// Two neutral complete airborne updates from vy=0. Stop on the first
// landing (the fresh rebound may be used), bonk or uncertain ceiling.
// A positive floor ID describes support, never proof of a usable route.
struct Follow { int refreshed=0,arrival=0,first=0,contact=0; };
Follow follow(M m){
    Follow r;
    auto &[x,y,z,s,a,f]=m;
    float h;
    for(int i=1;i<=2;++i){
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        f=floorAt(x,y,z,h);
        if(!f)return r;
        if(i==1)r.refreshed=f;
        s-=.35f;s-=1.f;
        float dx=.25f*(s*sn(a)),dz=.25f*(s*cs(a));
        bool bonk=false;
        for(int q=1;q<=4;++q){
            x+=dx;z+=dz;y-=float(i-1);
            int u=wall(x,y+150,z,50,q),v=wall(x,y+30,z,50,q);
            f=floorAt(x,y,z,h);
            if(!f||max(h,y)+160.f>=ceiling(x,z,h))return r;
            if(y<=h){
                if(live(f)){r.arrival=f;r.first=i;r.contact=1;}
                return r;
            }
            int id=u?u:v;
            if(id&&abs(int(s16(ts[id].ang-a)))>0x6000)bonk=true;
        }
        if(bonk)return r;
        if(live(f)){r.arrival=f;r.first=i;return r;}
    }
    return r;
}

// Match the existing minimum slide-components T11 measurement. This
// velocity-only regression is separate from the full-stick input grid.
void regression(){
    Entry p{};
    assert(startPoint(1510,993.00006103515625f,-5614.00048828125f,p));
    assert(p.input.y==-2369.000244140625f);
    Contacts c{}; Exit r;
    Motion m{-300.960968017578125f,55.231693267822265625f,305.98699951171875f,-14490};
    assert(roll(p,m,c,r)&&r.q==1&&c.t11&&r.end.f==1653);
    assert(r.end.x==919.00030517578125f&&r.end.z==-5597.5791015625f);
    auto a=follow(r.end);
    cerr<<"T11 comparison, next geometry "<<a.refreshed<<" neutral endpoint "
        <<a.arrival<<" on air move "<<a.first<<'\n';
}
// Stronger optional test. One full neutral airborne movement from
// Y+31 with vy=-32, a spent bounce and no timer transition. Check an
// unobstructed descent onto precisely the supplied ground sample.
// This is a local predecessor, not a controller history.
bool descent(const M &p){
    float v=p.s+1.35f;
    v-=.35f;v-=1.f;
    if(v!=p.s)return false;
    float vx=v*sn(p.a),vz=v*cs(p.a);
    float x=p.x-vx,z=p.z-vz,y=p.y+31.f,h;
    float oldX=x,oldZ=z;
    wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
    if(x!=oldX||z!=oldZ||!floorAt(x,y,z,h)||y<=h||y+160.f>=ceiling(x,z,h))return false;
    for(int q=1;q<=4;++q){
        x+=vx*.25f;z+=vz*.25f;y-=8;
        oldX=x;oldZ=z;
        wall(x,y+150,z,50,q);wall(x,y+30,z,50,q);
        int f=floorAt(x,y,z,h);
        if(x!=oldX||z!=oldZ||!f||max(h,y)+160.f>=ceiling(x,z,h))return false;
        if(y<=h)return q==4&&x==p.x&&z==p.z&&f==p.f&&h==p.y;
    }
    return false;
}

struct Example {Entry e;Exit r;Contacts c;float score;Follow next;bool straight;};
struct Totals {
    long samples=0,starts=0,trials=0,high=0,off=0,direct=0,overlap=0,tyler=0,clear=0;
    long straight=0,straightLive=0,straightNeutral=0;
    long neutral=0,returning=0,opposing=0,opposingReturns=0;
    map<tuple<int,int,int,int>,Example> best;
};
void add(Totals &stats,const Entry &p,const Exit &r,const Contacts &c){
    auto &m=r.end;
    ++stats.off;
    stats.direct+=live(m.f); stats.overlap+=c.pair; stats.tyler+=c.t11;
    bool clean=p.airClear&&!p.prior.size;
    stats.clear+=clean;
    Follow next=follow(m);
    bool incoming=descent(p.input);
    stats.straight+=incoming;stats.straightLive+=incoming&&live(m.f);
    stats.straightNeutral+=incoming&&next.arrival;
    bool back=!live(m.f)&&next.arrival;
    stats.neutral+=bool(next.arrival);stats.returning+=back;
    stats.opposing+=bool(c.opposedA);stats.opposingReturns+=back&&c.opposedA;
    int mode=c.t11?4:c.opposedA?3:c.pair?2:c.size>p.prior.size?1:0;
    auto key=make_tuple(r.edge,m.f,mode,c.opposedA*2048+c.opposedB);
    // Within a class, prefer unchanged entries then the largest
    // horizontal projection toward the box at comparable speed.
    float x=-6385.f-m.x,z=5770.f-m.z;
    float facing=(x*sn(m.a)+z*cs(m.a))/max(1.f,hypotf(x,z));
    float score=(next.arrival?4000.f:0.f)+(incoming?2000.f:0.f)+(clean?1000.f:0.f)+m.s*(1.f+.5f*facing);
    auto it=stats.best.find(key);
    if(it==stats.best.end()||it->second.score<score)stats.best[key]={p,r,c,score,next,incoming};
}

set<pair<float,float>> samples(const Tri &t,int density){
    set<pair<float,float>> out;
    float cx=0,cz=0;
    for(auto v:t.v){cx+=v.x;cz+=v.z;}
    cx/=3;cz/=3;
    out.emplace(cx,cz);
    for(int k=0;k<3;++k){
        auto a=t.v[k],b=t.v[(k+1)%3];
        int n=max(3,int(ceil(hypot(a.x-b.x,a.z-b.z)*density/120.)));
        for(int j=0;j<=n;++j){
            float x=a.x+(b.x-a.x)*(float(j)/n);
            float z=a.z+(b.z-a.z)*(float(j)/n);
            for(float d:{0.f,.01f,.16f,.5f})
                out.emplace(x+(cx-x)*d,z+(cz-z)*d);
        }
        for(float d:{.00001f,.001f,.04f,.3f})
            out.emplace(a.x+(cx-a.x)*d,a.z+(cz-a.z)*d);
    }
    if(t.id==1510){
        out.emplace(993.00006103515625f,-5614.00048828125f);
        out.emplace(993.25f,-5614.25f);
    }
    return out;
}
void survey(int id,Totals &stats,int density){
    auto &t=ts[id];
    vector<Entry> starts;
    for(auto [x,z]:samples(t,density)){
        ++stats.samples;
        Entry p{};
        if(startPoint(id,x,z,p))starts.push_back(p);
    }
    stats.starts=starts.size();
    vector<int> yaws;
    for(int a=-32768;a<32768;a+=2048/density)yaws.push_back(a);
    vector<float> speeds={205,235,273,306,330,376,418};
    if(id==1510){
        for(int a=-15200;a<=-13312;a+=64)yaws.push_back(a);
        speeds.push_back(307);
    }
    sort(yaws.begin(),yaws.end());
    yaws.erase(unique(yaws.begin(),yaws.end()),yaws.end());
    for(float speed:speeds)for(int yaw:yaws){
        Motion m=forward(t,speed,yaw);
        stats.trials+=starts.size();
        if(m.s<=200)continue;
        stats.high+=starts.size();
        for(auto &p:starts){
            p.input.a=yaw;p.input.s=speed;
            Contacts c{};
            Exit r;
            if(roll(p,m,c,r))add(stats,p,r,c);
        }
    }
}

void write(ostream &out,const Example &v){
    auto &p=v.e.input;auto &m=v.r.end;
    out<<p.f<<','<<p.x<<','<<p.y<<','<<p.z<<','<<p.s<<','<<p.a<<",0,"
       <<v.r.q<<','<<v.r.edge<<','<<m.f<<','<<m.x<<','<<m.y<<','<<m.z<<','<<m.s<<','<<m.a
       <<','<<v.c.list()<<','<<v.c.pair<<','<<v.c.t11<<','<<live(m.f)<<','<<v.score
       <<','<<v.r.h<<','<<v.r.preX<<','<<v.r.preY<<','<<v.r.preZ<<','<<v.c.list(true)
       <<','<<v.e.airClear<<','<<(v.e.prior.size==0)<<','<<(ts[p.f].y>=.9848077f)
       <<','<<v.c.opposedA<<','<<v.c.opposedB<<','<<v.next.refreshed<<','<<v.next.arrival
       <<','<<v.next.first<<','<<v.next.contact<<','<<v.straight<<'\n';
}
#ifndef PSS_RELAUNCH_MESH_LIBRARY
int main(int argc,char**argv){
    if(argc!=3){cerr<<"usage: relaunch_mesh OUTPUT_STEM DENSITY(1,2,4)\n";return 1;}
    string stem=argv[1];
    int density=atoi(argv[2]);
    assert(density==1||density==2||density==4);
    init();indexCeilings();regression();
    vector<int> floors;
    for(auto &t:ts)if(t.y>.01f&&live(t.id))floors.push_back(t.id);
    assert(floors.size()==465);
    vector<Totals> stats(floors.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int k=0;k<int(floors.size());++k)survey(floors[k],stats[k],density);
    ofstream out(stem+".csv"),counts(stem+"_counts.csv");
    assert(out&&counts);
    out<<setprecision(10);
    out<<"source,x,y,z,speed,yaw,rel,quarter,edge,over,endX,endY,endZ,endSpeed,endYaw,walls,paired,t11,live,score,height,preX,preY,preZ,contacts,airClear,noPrePush,flatBounce,opposedA,opposedB,refreshed,arrival,airAge,airContact,straight\n";
    counts<<"source,samples,starts,trials,high,off,live,paired,t11,clear,neutral,returning,opposing,opposingReturns,straight,straightLive,straightNeutral\n";
    long all=0,rows=0;
    for(int k=0;k<int(floors.size());++k){
        auto &s=stats[k];
        counts<<floors[k]<<','<<s.samples<<','<<s.starts<<','<<s.trials<<','<<s.high<<','
              <<s.off<<','<<s.direct<<','<<s.overlap<<','<<s.tyler<<','<<s.clear
              <<','<<s.neutral<<','<<s.returning<<','<<s.opposing<<','<<s.opposingReturns
              <<','<<s.straight<<','<<s.straightLive<<','<<s.straightNeutral<<'\n';
        for(auto &[key,v]:s.best)write(out,v);
        all+=s.trials;
        rows+=s.best.size();
    }
    cout<<"trials "<<all<<" retained "<<rows<<'\n';
}
#endif
