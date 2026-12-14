// Compare a controller trace against two finite sets of hypothetical changes.
// Build with -std=c++17 -O3 -ffp-contract=off -fopenmp and the decomp include path.
#include "../late-1042/search/motion.h"

constexpr float target = 314.2113037109375f;
struct Contacts {
    bool outer=false, pair=false;
    void step(int,float,float,float,int,float,float) { outer=false; }
    void touch(int q,float r,int id,float,float,float) {
        if (q && r==50 && id==1034 && outer) pair=true;
        outer = q && r==50 && id==903;
    }
};

struct Row {
    int n=0, ground=0, negative=0, yaw=0, vicinity=0, aligned=0, incoming=0;
    int pair=0, via1041=0, shortPair=0;
    float peak8=0, peak9=0;
    int start8=0, start9=0;
    // Use the known working noninteger position as an additional target.
    float closest=1e9;
    int best=0;
    M at{};
    void test(M m, int steps, int parameter) {
        ++n;
        bool seen=false;
        for(int i=0;i<steps;i++) {
            int w=frame(m);
            if(w<0) return;
            if(w==1041 || w==1045) seen=true;
            if(w==1008 && -m.s>peak8) { peak8=-m.s; start8=parameter; }
            if(w==1009 && -m.s>peak9) { peak9=-m.s; start9=parameter; }
        }
        ++ground;
        if(seen) ++via1041;
        assert(fabsf(m.s)==target);
        if(m.s!=-target) return;
        ++negative;
        if(m.a==-7554) ++yaw;
        if(m.x>=1685 && m.x<=1941 && m.z>=-5734 && m.z<=-5581) {
            ++vicinity;
            if(m.a==-7554) ++aligned;
        }
        float dist=hypotf(m.x-1769.0718994140625f,m.z+5631.66552734375f);
        if(dist<closest) { closest=dist; best=parameter; at=m; }
        Contacts events;
        bool right=false;
        for(int k=1;k<=5;k++) {
            int w=frame(m,events);
            if(k==1 && w==1189) {
                right=true;
                ++incoming;
            }
            if(w<0) {
                if(w==-1 && events.pair) {
                    ++pair;
                    if(right && k==5) ++shortPair;
                }
                break;
            }
        }
    }
    string line(const string& kind, int source) const {
        ostringstream out;
        out<<kind<<','<<source<<','<<n<<','<<ground<<','<<via1041<<','<<negative<<','<<yaw
           <<','<<vicinity<<','<<aligned<<','<<incoming<<','<<pair<<','<<shortPair;
        if(negative) out<<','<<best<<','<<setprecision(9)<<at.x<<','<<at.z<<','<<at.a<<','<<closest;
        else out<<",,,,,";
        out<<setprecision(9)<<','<<peak8<<','<<start8<<','<<peak9<<','<<start9;
        return out.str();
    }
};

int main() {
    init();
    vector<M> history;
    int s; M m;
    while(cin>>s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f) {
        assert(s==3608+int(history.size()));
        history.push_back(m);
    }
    assert(history.size()==63);
    m=history.front();
    for(int i=1;i<=62;i++) {
        int w=frame(m); auto& ref=history[i];
        assert(w>=0 && m.x==ref.x && m.y==ref.y && m.z==ref.z &&
               m.s==ref.s && m.a==ref.a && m.f==ref.f);
    }
    vector<string> rows(74);
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<74;j++) {
        Row count;
        if(j<11) {
            // Yaw-zero room starts. The back wall keeps Z at 6475 before
            // four flat quarters. All binary32 X between the two side offsets.
            int steps=58+j;
            float v=target+steps,z=6475;
            for(int q=0;q<4;q++) z-=v/4;
            for(int raw=-7536*2048; raw<=-5178*2048; raw++)
                count.test({raw/2048.f,-4587,z,-v,0,1794},steps,raw);
            rows[j]=count.line("room",steps);
        } else {
            int k=j-11;
            for(int a=-32768;a<32768;a++) {
                M trial=history[k];
                trial.a=a;
                count.test(trial,62-k,a);
            }
            rows[j]=count.line("facing",3608+k);
        }
    }
    cout<<"test,source,starts,ground,via_1041_or_1045,negative,yaw,rectangle,aligned,"
          "next_1189,pair,five_step_pair,nearest_parameter,x,z,facing,distance,peak8,start8,peak9,start9\n";
    for(const auto& row:rows) cout<<row<<"\n";
}
