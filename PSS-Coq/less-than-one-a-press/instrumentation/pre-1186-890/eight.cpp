// Diagnostic only. Try one free facing on dash, then the prescribed
// heading for the final eight quarters into 1044. Keep signed speed.
#include "../late-1042/search/motion.h"

struct Result {
    long ground=0, positive=0, turn=0, strip=0;
    float best=1e9;
    M closest{};
    int angle=0;
    void trial(M m, int a, int n) {
        m.a=a;
        for(int j=0;j<n;j++) if(frame(m)<0) return;
        ground++;
        if(m.s<0) return;
        assert(m.s==324.2113037109375f);
        positive++;
        float d=hypotf(m.x-1802,m.z+4154.47509765625f);
        if(d<best) { best=d; closest=m; angle=a; }
        m.a=-19922;
        if(frame(m)!=0) return;
        int w=frame(m);
        if(w!=1044 && w!=1049) return;
        turn++;
        if(frame(m)!=0 || frame(m)!=0) return;
        if(m.a==-11646 && m.x==2050.531982421875f && m.y==-2175.08544921875f &&
           m.z>=-4663.54296875f && m.z<=-4663.10888671875f) strip++;
    }
};

int main() {
    init();
    vector<M> in;
    int n;
    M p;
    while(cin>>n>>p.x>>p.y>>p.z>>p.s>>p.a>>p.f) {
        assert(n==3608+int(in.size()));
        in.push_back(p);
    }
    assert(in.size()==63 && in[58].s==-324.2113037109375f);
    Result control;
    control.trial({1802.f,-2114.735595703125f,-4154.47509765625f,324.2113037109375f,-19922,1518},-19922,0);
    assert(control.strip==1);
    vector<Result> rows(59);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<=58;i++) {
        Result r;
        for(int a=-32768;a<=32767;a++) r.trial(in[i],a,58-i);
        rows[i]=r;
    }
    int k=0;
    long ground=0,positive=0,turn=0,strip=0;
    for(int i=0;i<=58;i++) {
        const auto& r=rows[i];
        ground+=r.ground;
        positive+=r.positive;
        turn+=r.turn;
        strip+=r.strip;
        if(r.best<rows[k].best) k=i;
    }
    cout<<"At 3666: ground "<<ground<<", positive "<<positive
        <<", through 1044/1049 "<<turn<<", exact "<<strip<<endl;
    auto& v=rows[k];
    cout<<"Nearest positive arrival to the 1802 example: "<<setprecision(10)<<v.best
        <<" from sample "<<3608+k<<" yaw "<<v.angle<<" at";
    v.closest.print();
    cout<<endl;
}
