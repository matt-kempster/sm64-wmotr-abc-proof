// Replay the final flat-room movement and follow static deceleration to
// the exact target speed. Assumes a yaw-zero departure from Z = 6475.
#include "../late-1042/search/motion.h"
struct History {
    bool eight=false, nine=false, seven=false;
    void step(int,float,float,float,int,float,float) {}
    void touch(int,float,int w,float,float,float) {
        eight |= w==1008;
        nine |= w==1009;
        seven |= w==1007;
    }
};
constexpr float target=317.2113037109375f;
struct Nearest {
    float dist=1e9f;
    float initX=0;
    M state{};
    void update(float start, const M& m) {
        float d=hypotf(m.x-1622.33544921875f,m.z-clamp(m.z,-5041.17431640625f,-5040.7373046875f));
        if(d<dist) { dist=d; state=m; initX=start; }
    }
    void write(ostream& out) const {
        if(!initX) out<<",,,,,";
        else out<<','<<initX<<','<<state.x<<','<<state.z<<','<<state.a<<','<<dist;
    }
};
static string scan(int n) {
    int total=0, blocked=0, hits=0, lost=0, ok=0, positive=0, clear=0, desired=0, angular=0, w41=0;
    Nearest pos,neg,clean;
    for(int raw=-7536*2048;raw<=-5178*2048;raw++) {
        float x=float(raw)/2048;
        M m{x,-4587,6475,-(target+n+1),0,1795};
        ++total;
        History history;
        // The first movement uses the exit speed. A turn on the flat
        // platform stops the test instead of counting as a road bounce.
        if(frame(m,history)!=0 || m.a!=0 || m.s!=-(target+n)) {++blocked;continue;}
        int w=0;
        for(int j=0;j<n;j++) {
            w=frame(m,history);
            if(w<0 || history.eight) break;
        }
        if(history.eight) {++hits;continue;}
        if(w<0) {++lost;continue;}
        ++ok;
        assert(fabs(m.s)==target);
        if(m.s<0) { neg.update(x,m); continue; }
        ++positive;
        pos.update(x,m);
        if(!history.seven && !history.nine) {++clear;clean.update(x,m);}
        if(m.a==-20470) ++angular;
        if(m.x==1622.33544921875f && m.z>=-5041.17431640625f && m.z<=-5040.7373046875f) ++desired;
        if(m.x>1000 && m.z < -4300 && frame(m,history)==1041) ++w41;
    }
    assert(total==blocked+hits+lost+ok);
    ostringstream out;
    out<<setprecision(9)<<n<<','<<target+n<<','<<total<<','<<blocked<<','<<hits<<','<<lost<<','<<ok<<','<<positive<<','<<clear<<','<<angular<<','<<desired<<','<<w41;
    pos.write(out); neg.write(out); clean.write(out);
    return out.str();
}
int main(){
    init();
    cout<<"updates,exit_speed,starts,first_stop,contact1008,other_stop,survive,positive,clean_positive,yaw,strip_xz,near_then_1041";
    for(string k: {"pos","neg","clean"}) for(string f: {"start","x","z","yaw","distance"}) cout<<','<<k<<'_'<<f;
    cout<<endl;
    vector<string> res(28);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<28;i++) res[i]=scan(65-i);
    for(auto& row:res) cout<<row<<'\n';
}
