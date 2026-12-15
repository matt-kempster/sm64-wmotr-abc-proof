// Enumerate binary32 rear X coordinates, with flat departures chosen to
// reach the target speed under unit loss. Separate different first bends.
#include "../late-1042/search/motion.h"
constexpr float target=324.2113037109375f;
constexpr float X=1802, Z=-4154.47509765625f;
constexpr int yaw=-19922;

struct Contact {
    bool rail=false;
    void step(int,float,float,float,int,float,float) {}
    void touch(int,float,int id,float,float,float) { if(id==1008) rail=true; }
};
struct Near {
    M state{};
    int raw=0;
    float d=1e9f;
    void test(M m,int k) {
        auto h=hypotf(m.x-X,m.z-Z);
        if(h<d) { state=m; d=h; raw=k; }
    }
    void write(ostream& o) const {
        if(!raw) o<<",,,,,";
        else o<<','<<raw<<','<<state.x<<','<<state.z<<','<<state.a<<','<<d;
    }
};
struct Count {
    int trials=0, ok=0, plus=0, skip=0, align=0, match=0, w44=0, proper=0;
    Near positive, negative, clean;
    void sample(int raw,M m,bool survives,bool touched) {
        trials++;
        if(!survives) return;
        ok++;
        assert(fabs(m.s)==target);
        if(m.s<0) { negative.test(m,raw); return; }
        plus++;
        positive.test(m,raw);
        if(!touched) { skip++; clean.test(m,raw); }
        if(m.a==yaw) {
            align++;
            if(m.x==X && m.z==Z) match++;
        }
        if(m.x>650 && m.z<-2900 && frame(m)==0) {
            int w=frame(m);
            if(w==1044 || w==1049) {
                w44++;
                if(m.a==-11646) proper++;
            }
        }
    }
    void line(ostream& o,int n,int first) const {
        o<<n<<','<<target+n<<','<<first<<','<<trials<<','<<ok<<','<<plus<<','<<skip
         <<','<<align<<','<<match<<','<<w44<<','<<proper;
        positive.write(o); negative.write(o); clean.write(o);
        o<<'\n';
    }
};
string scanGrid(int n) {
    map<int,Count> rows;
    for(int raw=-7536*2048;raw<=-5178*2048;raw++) {
        M m{raw/2048.f,-4587,6475,-(target+n+1),0,1795};
        Contact seen;
        int first=0;
        bool ok=frame(m,seen)==0;
        if(!ok) first=-1;
        for(int i=0;ok && i<n;i++) {
            int w=frame(m,seen);
            if(w<0) ok=false;
            else if(w && first==0) first=w;
        }
        rows[first].sample(raw,m,ok,seen.rail);
    }
    ostringstream out;
    out<<setprecision(10);
    for(auto& kv:rows) kv.second.line(out,n,kv.first);
    return out.str();
}
int main() {
    init();
    M check{X,-2114.06298828125f,Z,target,yaw,1518};
    assert(frame(check)==0 && frame(check)==1044 && check.a==-11646);
    assert(frame(check)==0 && frame(check)==0);
    assert(check.x==2050.531982421875f && check.z==-4663.193359375f);
    cout<<"losses,exit_speed,first_turn,trials,survive,positive,no_1008,yaw,exact_xz_yaw,local_1044,correct_exit_yaw";
    for(string prefix: {"pos","neg","clean"}) for(string field: {"raw","x","z","yaw","distance"})
        cout<<','<<prefix<<'_'<<field;
    cout<<endl;
    // Includes slower starts, even those the travel test would reject.
    vector<string> rows(14);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<14;i++) rows[i]=scanGrid(58-i);
    for(auto& row:rows) cout<<row;
}
