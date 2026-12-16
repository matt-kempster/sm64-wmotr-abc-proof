// Pick the fastest westbound 1190 and 1191 observations for JP input trials.
// Read the deduplicated output of charge-downhill.py on stdin.
#include "../late-1042/search/motion.h"

struct Turn {
    int count = 0, update = 0;
    M state{};
    string inputs;
};

int main() {
    init();
    map<int, Turn> turns;
    string line;
    int starts = 0;
    while(getline(cin,line)){
        M m{};
        int x, a, b, u, v;
        istringstream r(line);
        if(!(r>>x>>a>>b>>u>>v>>m.x>>m.y>>m.z>>m.s)) return 1;
        ++starts;
        for(int j=3612; j<=3705; ++j){
            int wall = frame(m);
            if(wall < 0) break;
            if((wall==1190 || wall==1191) && m.s*sn(m.a)<0){
                auto &t = turns[wall];
                ++t.count;
                if(abs(m.s)>abs(t.state.s)){
                    t.state = m;
                    t.inputs = line;
                    t.update = j;
                }
            }
        }
    }
    cout<<"starts "<<starts<<"\n";
    for(auto &[wall,t]:turns){
        cout<<"wall "<<wall<<" observations "<<t.count<<" fastest "<<t.update;
        t.state.print();
        cout<<"\ninputs "<<t.inputs<<"\n";
    }
}
