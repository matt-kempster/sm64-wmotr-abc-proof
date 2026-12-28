// Conditional approach from the room floor. Inherit all support,
// ceiling, state and movement checks from the full PSS launch survey.
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

struct Path {
    Example e;
    float contactX=0,contactY=0,contactZ=0;
    int land=0,age=0;
};
struct Statistics {
    long tested=0,off=0,liveOff=0,straight=0,back=0,early=0;
    map<tuple<int,int,int>,Path> best;
};

// The incoming lower floor is at -4587. At that height any non-death
// floor is a contact if y<=h. Record the first such contact with neutral
// controls. Reject paths that bonk earlier or rely on ceiling behavior.
void firstLanding(Path &path){
    auto [x,y,z,s,a,f]=path.e.r.end;
    for(int j=1;j<=5;++j){
        float h;
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        if(!floorAt(x,y,z,h))return;
        s-=.35f;s-=1.f;
        bool kb=false;
        for(int q=1;q<=4;++q){
            x+=.25f*(s*sn(a));z+=.25f*(s*cs(a));y-=float(j-1);
            int u=wall(x,y+150,z,50,q),v=wall(x,y+30,z,50,q);
            f=floorAt(x,y,z,h);
            if(!f||max(y,h)+160.f>=ceiling(x,z,h))return;
            if(y<=h){
                if(live(f)){
                    path.contactX=x;path.contactY=h;path.contactZ=z;
                    path.age=j;path.land=f;
                }
                return;
            }
            int w=u?u:v;
            if(w&&abs(int(s16(ts[w].ang-a)))>0x6000)kb=true;
        }
        if(kb)return;
    }
}

void probe(Statistics &z,const Entry &p,const Exit &r,const Contacts &c){
    ++z.off;
    z.liveOff+=live(r.end.f);
    bool clean=descent(p.input);
    z.straight+=clean;
    Path path{{p,r,c,0,follow(r.end),clean}};
    firstLanding(path);
    z.back+=bool(path.land);
    bool before=path.land&&path.contactZ<5770.f;
    z.early+=before;
    auto key=make_tuple(bool(live(r.end.f)),clean,!path.land?0:before?1:2);
    auto it=z.best.find(key);
    auto rank=[](const Path &v){
        return make_tuple(v.e.e.input.s,v.contactZ,v.e.e.input.z);
    };
    if(it==z.best.end()||rank(path)<rank(it->second))z.best[key]=path;
}

void details(const Path &v,ostream &o){
    auto p=v.e.e;
    auto [x,y,z,s,a,f]=p.input;
    Motion m=forward(ts[f],s,a);
    float dx=0,dz=0;
    o<<"departure "<<f<<" x "<<x<<" y "<<y<<" z "<<z<<" speed "<<s<<" yaw "<<a
     <<" out "<<m.s<<" straight "<<v.e.straight<<'\n';
    for(int i=1;i<=v.e.r.q;++i){
        float u=x+ts[f].y*(m.vx*.25f),w=z+ts[f].y*(m.vz*.25f);
        o<<"q"<<i<<" from "<<f<<" intended "<<u<<' '<<y<<' '<<w;
        float rx=u,rz=w,h;
        Contacts c{};
        wall(u,y+30,w,24,i,c);wall(u,y+60,w,50,i,c);
        dx+=u-rx;dz+=w-rz;
        f=floorAt(u,y,w,h);
        o<<" corrected "<<u<<' '<<w<<" floor "<<f<<" height "<<h
         <<" net XZ "<<dx<<' '<<dz<<" pushes "<<c.list(true)<<'\n';
        if(i==v.e.r.q)assert(f==v.e.r.end.f&&u==v.e.r.end.x&&w==v.e.r.end.z);
        x=u;z=w;y=h;
    }
    o<<"first contact "<<v.land<<" age "<<v.age<<" XYZ "
     <<v.contactX<<' '<<v.contactY<<' '<<v.contactZ<<"\n\n";
}

int main(int argc,char**argv){
    if(argc!=2){cerr<<"usage: relaunch_mesh_room OUTPUT_STEM\n";return 1;}
    init();indexCeilings();regression();
    string stem=argv[1];
    ofstream counts(stem+"_counts.csv"),examples(stem+".txt");
    assert(counts&&examples);
    examples<<setprecision(10);
    counts<<"source,speed,starts,tested,off,liveOff,straight,back,beforeBoxZ\n";
    for(int f:{1783,1785,1791}){
        auto points=samples(ts[f],4);
        for(int z=4880;z<=5320;z+=8)
            for(int x=-6850;x<=-5890;x+=4)
                points.emplace(x-.25f,z+.25f);
        for(float z:{5110.f,5116.99f,5117.25f,5187.99f,5254.99f,5270.9995f,5320.99f})
            for(int x=-6850;x<=-5890;++x)
                points.emplace(x-.25f,z);
        vector<Entry> starts;
        for(auto [x,z]:points){
            Entry e{};
            if(z>=4880&&startPoint(f,x,z,e))starts.push_back(e);
        }
        vector<float> speeds={205,208,210,215,220,225,230,235,240,250,260,270,280,290,300,310,
                              320,330,340,350,360,370,380,390,400,408,409,410,415,418,420};
        for(int s=281;s<310;++s)speeds.push_back(s);
        sort(speeds.begin(),speeds.end());
        speeds.erase(unique(speeds.begin(),speeds.end()),speeds.end());
        vector<Statistics> stats(speeds.size());
        #pragma omp parallel for schedule(dynamic,1)
        for(int j=0;j<int(speeds.size());++j){
            auto &row=stats[j];
            float speed=speeds[j];
            for(int yaw=-16384;yaw<=16384;yaw+=256){
                Motion m=forward(ts[f],speed,yaw);
                if(m.s<=200)continue;
                for(auto &e:starts){
                    ++row.tested;
                    Contacts c{};Exit r;
                    if(!roll(e,m,c,r))continue;
                    Entry p=e;
                    p.input.s=speed;p.input.a=yaw;
                    probe(row,p,r,c);
                }
            }
        }
        for(int j=0;j<int(speeds.size());++j){
            auto &s=stats[j];
            counts<<f<<','<<speeds[j]<<','<<starts.size()<<','<<s.tested<<','<<s.off
                  <<','<<s.liveOff<<','<<s.straight<<','<<s.back<<','<<s.early<<'\n';
            for(auto &[k,v]:s.best)details(v,examples);
        }
    }
}
