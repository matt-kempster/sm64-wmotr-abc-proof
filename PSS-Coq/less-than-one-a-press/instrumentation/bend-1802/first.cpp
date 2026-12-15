// Compare first bends from flat rear departures that would yield the
// desired speed under unit losses. budget.py checks the bound from these
// maximal X coordinates, granting a free change of direction at the bend.
#include "../late-1042/search/motion.h"

struct Row {
    int count=0;
    float x=-10000,z=0;
    int raw=0;
    void sample(int k,const M& m) {
        count++;
        if (m.x>x) { x=m.x; z=m.z; raw=k; }
    }
};

string scan(int n) {
    map<pair<int,int>,Row> rows;
    int trials=0;
    for(int raw=-7536*2048;raw<=-5178*2048;raw++) {
        M m{raw/2048.f,-4587,6475,-(324.2113037109375f+n+1),0,1795};
        if(frame(m)!=0) continue;
        trials++;
        for(int j=1;j<=n;j++) {
            int w=frame(m);
            if(w==0) continue;
            if(w>0) rows[{w,n-j}].sample(raw,m);
            break;
        }
    }
    ostringstream out;
    out<<setprecision(14);
    for(auto& [key,r]:rows) {
        out<<n<<','<<trials<<','<<key.first<<','<<key.second<<','<<r.count<<','
           <<r.raw<<','<<double(r.x)<<','<<double(r.z)<<'\n';
    }
    return out.str();
}
int main() {
    init();
    cout<<"losses,starts,wall,remaining,count,raw,max_x,z_at_max"<<endl;
    vector<string> lines(14);
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<14;j++) lines[j]=scan(58-j);
    for(auto& s:lines) cout<<s;
}
