// Reconstruct the floor probes between 3614 and first contact with the bend.
// Input: corridor.py output in corridor.txt and the local JP surfaces dump.
#include "../late-1042/search/motion.h"

bool bend(int w) { return w==1135 || w==1136 || w==1139; }
bool road(int f) {
    return (f>=776 && f<=778) || f==782 || f==1658 || f==1659 ||
        f==1585 || f==1389 || (1404<=f && f<=1417) ||
        (1419<=f && f<=1421) || f==1423;
}
double residual(int id, int x, int z, float h) {
    auto p=ts[id].v;
    long long a=p[1].x-p[0].x,b=p[1].y-p[0].y,c=p[1].z-p[0].z;
    long long d=p[2].x-p[0].x,e=p[2].y-p[0].y,f=p[2].z-p[0].z;
    double exact=p[0].y-double((b*f-c*e)*(x-p[0].x)+(a*e-b*d)*(z-p[0].z))/(c*d-a*f);
    return abs(exact-h);
}
struct Stats {
    long long n=0;
    float minRise=1e4,maxRise=-1e4,maxDz=-1e4;
    double err=0;
    void add(float rise,float dz,double r) {
        n++; minRise=min(minRise,rise);maxRise=max(maxRise,rise);
        maxDz=max(maxDz,dz);err=max(err,r);
    }
    void show(const char* name) const {
        cout<<name<<" quarters "<<n<<" rise "<<minRise<<" to "<<maxRise
            <<" maxDz "<<maxDz<<" planeError "<<err<<'\n';
    }
};
struct Probe {
    Stats before,through;
    int first=0,firstq=0,steps=0;
    float lastZ;
    void touch(int q,float,int id,float,float,float) {
        if(!first && bend(id)) {first=id; firstq=q;}
    }
    void step(int q,float x,float y,float z,int f,float,float) {
        // Repeat the same resolution on a copy, to inspect the final floor.
        float h;
        wall(x,y+30,z,24,q,*this);wall(x,y+60,z,50,q,*this);
        int next=floorAt(x,y,z,h);
        assert(road(f) && road(next));
        double err=residual(next,x,z,h);
        assert(err<=1 && int(z)-int(lastZ)<=300 && y<=h+100.f);
        if(!first) before.add(h-y,z-lastZ,err);
        through.add(h-y,z-lastZ,err);
        lastZ=z; steps++;
    }
};

void strip() {
    float smallest=100,largest=0,span=0;
    double err=0;
    int count=0;
    for(int x=-5901;x<=-5895;x++) {
        vector<float> ys;
        for(int z=4067;z>=-4370;z--) {
            float h;
            int f=floorAt(x,-3500,z,h);
            assert(road(f));
            err=max(err,residual(f,x,z,h));
            if(!ys.empty()) {
                float dy=h-ys.back(); assert(dy>0);
                smallest=min(smallest,dy); largest=max(largest,dy);
            }
            if(ys.size()>=95) span=max(span,h-ys[ys.size()-95]);
            ys.push_back(h);count++;
        }
    }
    cout<<"integer samples "<<count<<" single-unit rise "<<smallest<<" to "<<largest
        <<" 95-unit max "<<span<<" planeError "<<err<<'\n';
}

struct First {
    bool corner=false;
    void step(int,float,float,float,int,float,float) {}
    void touch(int,float,int w,float,float,float) { corner |= bend(w); }
};
// Diagnostic only: grant all 2047 negative-Z movement bins at the mouth,
// keep low four yaw bits zero, use the same ground approximation.
// Check for flight on every update from 3615 until the first push by the
// bend, passing the far end of 1135, or losing the original speed budget.
int yawTrial(M m, int yaw, int index, ofstream& air) {
    m.a=yaw;
    for(int i=1;i<=77;i++) {
        First obs;
        M prev=m;
        int w=frame(m,obs);
        if(obs.corner) return 0;
        if(w==-1) {
            #pragma omp critical
            air<<index<<' '<<yaw<<' '<<i<<' '<<m.s<<' '<<m.a<<' '<<m.x<<' '<<m.y<<' '<<m.z
               <<' '<<prev.f<<' '<<m.f<<'\n';
            return 2;
        }
        if(m.z<=-4473) return 1;
        if(w<0 || m.z>4067) return 3;
    }
    return 4;
}
int main() {
    init();
    cout<<setprecision(13);
    strip();
    ifstream input("corridor.txt");
    int u,v,n,b,updates=0;
    M m{},want;
    map<tuple<int,int,int>,int> contacts;
    set<tuple<float,float,float,int>> seen;
    vector<M> starts;
    Probe obs{};
    while(input>>u>>v>>n>>want.x>>want.y>>want.z>>want.s>>want.a>>want.f>>b) {
        if(n==3614) {
            assert(road(want.f) && residual(want.f,want.x,want.z,want.y)<=1);
            if(seen.emplace(want.x,want.y,want.z,want.f).second) starts.push_back(want);
            m=want;
            obs.first=0; obs.lastZ=m.z;
            continue;
        }
        obs.steps=0;
        int w=frame(m,obs);
        assert(w>=0 && obs.steps==4);
        assert(m.x==want.x && m.y==want.y && m.z==want.z && m.s==want.s &&
               m.a==want.a && m.f==want.f && b==obs.first);
        if(b) contacts[{n,b,obs.firstq}]++;
        updates++;
    }
    assert(input.eof() && updates==7553);
    cout<<updates<<" updates "<<starts.size()<<" distinct mouth positions\n";
    for(auto [key,count]:contacts) {
        auto [at,id,q]=key;
        cout<<"first "<<at<<" wall "<<id<<" quarter "<<q<<" count "<<count<<'\n';
    }
    obs.before.show("before");
    obs.through.show("through");
    // cos(yaw)>0 exactly at table indices -1023 through 1023.
    ofstream air("corridor-air.txt"); air<<setprecision(16);
    long long counts[5]={};
    #pragma omp parallel for schedule(dynamic) reduction(+:counts[:5])
    for(int i=0;i<int(starts.size());i++)
        for(int j=-1023;j<=1023;j++)
            counts[yawTrial(starts[i],16*j,i,air)]++;
    cout<<"yaw grid corner/depth/air/other-exit/timeout";
    for(auto c:counts) cout<<' '<<c;
    cout<<'\n';
}
