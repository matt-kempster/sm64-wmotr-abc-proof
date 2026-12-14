// Static first-person deceleration, including turns on 1008.
// Compare against JP positions, then try flat-room starts and a single change in yaw.
#include "../late-1042/search/motion.h"
constexpr float goal=320.2113037109375f, X=2050.531982421875f;
constexpr float zlow=-4663.54296875f, zhigh=-4663.10888671875f;
constexpr int yaw=-11646;

struct Touch {
    bool outer=false, pair=false;
    void step(int,float,float,float,int,float,float) { outer=false; }
    void touch(int q,float r,int t,float,float,float) {
        if(q && r==50 && t==1034 && outer) pair=true;
        outer=q && r==50 && t==903;
    }
};

struct Best {
    float distance=1e9f;
    M at{};
    int id=0;
    void check(const M& m,int key) {
        float d=hypotf(m.x-X,m.z-clamp(m.z,zlow,zhigh));
        if(d<distance) { distance=d; id=key; at=m; }
    }
    void print(ostream& out) const {
        if(!at.s) out<<",,,,,";
        else out<<','<<id<<','<<at.x<<','<<at.z<<','<<at.a<<','<<distance;
    }
};

struct Counts {
    int starts=0, ground=0, negative=0, heading=0, strip=0, matches=0;
    int turn=0, direction=0, sequence=0, launches=0, from44=0;
    Best neg, positive, aligned;
    void trial(M m, int n, int key, bool room) {
        starts++;
        // For room trials include the movement off the flat rear wall.
        if(room && frame(m)!=0) return;
        int prev=0;
        for(int j=0;j<n;j++) {
            int w=frame(m);
            if(w<0) return;
            if(j==n-3) prev=w;
        }
        ground++;
        assert(fabsf(m.s)==goal);
        if(m.s>0) { positive.check(m,key); return; }
        negative++;
        neg.check(m,key);
        if(m.a==yaw) { heading++; aligned.check(m,key); }
        if(m.x==X && m.z>=zlow && m.z<=zhigh) {
            strip++;
            if(m.a==yaw && m.y==-2175.08544921875f) matches++;
        }
        if(prev==1044 || prev==1049) from44++;
        if(frame(m)!=1186) return;
        turn++;
        if(m.a==-20470) direction++;
        for(int j=2;j<=7;j++) {
            int w=frame(m);
            if(w!=((j==4)?1041:(j==7)?1189:0)) return;
        }
        sequence++;
        for(int j=8;j<=11;j++) {
            Touch t;
            int w=frame(m,t);
            if(j==11 && w==-1 && t.pair) launches++;
            if(w) return;
        }
    }
    string line(string kind,int k) const {
        ostringstream o;
        o<<kind<<','<<k<<','<<starts<<','<<ground<<','<<negative<<','<<heading
         <<','<<strip<<','<<matches<<','<<from44<<','<<turn<<','<<direction<<','<<sequence
         <<','<<launches<<setprecision(9);
        neg.print(o); positive.print(o); aligned.print(o);
        return o.str();
    }
};

int main(int argc, char** argv) {
    bool dash=argc==2 && string(argv[1])=="dash";
    assert(argc==1 || dash);
    init();
    vector<M> history;
    M m;
    int n;
    while(cin>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f) {
        assert(n==3608+(int)history.size());
        history.push_back(m);
    }
    assert(history.size()==63);
    m=history.front();
    for(int i=1;i<=62;i++) {
        int w=frame(m);
        auto v=history[i];
        assert(w>=0 && m.x==v.x && m.y==v.y && m.z==v.z && m.s==v.s && m.a==v.a && m.f==v.f);
    }
    // The recorded upper 1044 departure is a positive control.
    Counts control;
    control.trial({1478.74462890625f,-2145.845947265625f,-4384.12060546875f,
                   -(goal+2),yaw,1518},2,0,false);
    assert(control.matches==1 && control.launches==1);
    cout<<"test,source,starts,ground,negative,yaw,strip_xz,exact,turn44_two_back,turn86,yaw86,through89,pair";
    for(string prefix:{"neg","pos","aligned"})
        for(string field:{"key","x","z","yaw","distance"}) cout<<','<<prefix<<'_'<<field;
    cout<<endl;
    int rooms=dash ? 0 : 20, last=dash ? 62 : 56, angles=last+1;
    assert(fabsf(history[last].s)==goal);
    vector<string> rows(rooms+angles);
    #pragma omp parallel for schedule(dynamic)
    for(int k=0;k<rooms+angles;k++) {
        Counts c;
        if(k<rooms) {
            int steps=62-k;
            for(int i=-7536*2048;i<=-5178*2048;i++)
                c.trial({i/2048.f,-4587,6475,-(goal+steps+1),0,1795},steps,i,true);
            rows[k]=c.line("room",steps);
        } else {
            int a=k-rooms;
            for(int i=-32768;i<=32767;i++) {
                M r=history[a];
                r.a=i;
                c.trial(r,last-a,i,false);
            }
            rows[k]=c.line("facing",3608+a);
        }
    }
    for(auto& r:rows) cout<<r<<'\n';
}
