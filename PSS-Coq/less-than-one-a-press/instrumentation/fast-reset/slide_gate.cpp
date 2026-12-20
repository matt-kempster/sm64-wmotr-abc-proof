// First chance to leave the ground on archived deceleration approaches.
// Use the established static road frame, with no inserted actions or facings.
#include "../late-1042/search/motion.h"

struct Heights {
    float previous=0, maxDrop=-1e6f;
    int count=0, q=0;
    void finish(float y) {
        if(count && previous-y>maxDrop) { maxDrop=previous-y; q=count; }
    }
    void step(int i,float,float y,float,int,float,float) {
        finish(y);
        previous=y;
        count=i;
    }
    void touch(int,float,int,float,float,float) {}
};

struct Summary {
    int visited=0, dropped=0, blocked=0, arrived=0, cutoff=0, otherTurn=0;
    float maximum=-1e6f;
    string witness;
    void record(const Heights &z,int b,int id,int t,int wall) {
        if(z.maxDrop>maximum) {
            maximum=z.maxDrop;
            ostringstream os;
            os<<b<<"/"<<id<<" sample "<<t<<" quarter "<<z.q<<" final result "<<wall;
            witness=os.str();
        }
    }
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init();
    int batch,id,t0,total=0;
    map<string,Summary> stats;
    // Direct approach diagnostic only. Ignore height, wall pushes and later
    // collisions. Compare the signed movement ray to a point near the overlap.
    struct Aim {
        int count=0, fast=0, over1653=0;
        double closest=181, miss=1e9, peak=0;
        int b=0, id=0;
        void add(const M &m,int batch,int row) {
            count++;
            peak=max(peak,fabs(double(m.s)));
            if(fabsf(m.s)<306.f) return;
            fast++;
            over1653+=(m.f==1653);
            double x=919.-m.x, z=-5600.-m.z;
            double vx=m.s*sn(m.a), vz=m.s*cs(m.a);
            double delta=atan2(fabs(x*vz-z*vx),x*vx+z*vz);
            double deg=delta*180/acos(-1.);
            if(deg<closest) { closest=deg; b=batch; id=row; }
            // Even grant a 2 degree cone at all distances. At forward speed
            // >=306, atan(10/306) < 2 degrees for ordinary freefall.
            double outside=max(0.,delta-acos(-1.)/90);
            miss=min(miss,hypot(x,z)*sin(min(acos(-1.)/2,outside)));
        }
    };
    map<int,Aim> exits;
    M m;
    while(cin>>batch>>id>>t0>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        total++;
        vector<int> turns;
        vector<string> active;
        for(int t=t0+1;t<=3730 && fabsf(m.s)>=280;t++){
            Heights obs;
            int wallId=frame(m,obs);
            // On a drop, frame retains the old Mario Y. Measure to the new floor.
            if(wallId==-1) {
                float floorY;
                int landed=floorAt(m.x,m.y,m.z,floorY);
                assert(landed==m.f && m.y>floorY+100.f);
                obs.finish(floorY);
                if(!active.empty()) {
                    exits[turns.back()].add(m,batch,id);
                    exits[0].add(m,batch,id);
                    if(find(active.begin(),active.end(),"from_1055")!=active.end()) {
                        assert(turns.at(6)==1007);
                        exits[-1007].add(m,batch,id);
                    }
                    cout<<"drop "<<batch<<" "<<id<<" "<<t<<" "<<setprecision(9)
                        <<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<floorY;
                    for(auto w:turns) cout<<" "<<w;
                    cout<<"\n";
                }
            } else if(wallId!=-2) obs.finish(m.y);
            for(auto &key:active) {
                auto &r=stats[key];
                r.record(obs,batch,id,t,wallId);
                if(wallId==-1) r.dropped++;
                else if(wallId<0) r.blocked++;
                else if(wallId==1014) r.arrived++;
                else if(wallId>0 && key.find("direct_")==0) r.otherTurn++;
            }
            if(wallId>0) active.erase(remove_if(active.begin(),active.end(),
                [](const string &k){return k.find("direct_")==0;}),active.end());
            if(wallId<0 || wallId==1014) {active.clear(); break;}
            if(!wallId) continue;
            turns.push_back(wallId);
            // Latch once per start, after precisely the given initial turns.
            auto add=[&](const string &key){
                stats[key].visited++;
                active.push_back(key);
            };
            if(turns==vector<int>{770,779,770}) {
                add("from_three_turns"); add("direct_770");
            }
            if(turns==vector<int>{770,779,770,1128}) {
                add("from_1128"); add("direct_1128");
            }
            if(turns==vector<int>{770,779,770,1128,1209}) add("direct_1209");
            if(turns==vector<int>{770,779,770,1128,1210}) add("direct_1210");
            if(turns==vector<int>{770,779,770,1128,1209,1055}) {
                add("from_1055"); add("direct_1055");
            }
            if(turns==vector<int>{770,779,770,1128,1210,1056}) {
                add("from_1056"); add("direct_1056");
            }
        }
        for(auto &key:active) stats[key].cutoff++;
    }
    // 0 covers all drops, -1007 covers the 1055 to 1007 detour.
    for(auto &[key,r]:exits){
        if(!r.fast && key!=-1007) continue;
        cout<<"departure "<<key<<" count "<<r.count<<" peak "<<r.peak
            <<" fast "<<r.fast<<" over1653 "<<r.over1653;
        if(r.fast) cout<<" minDegrees "<<r.closest<<" at "<<r.b<<"/"<<r.id
                       <<" minMissWith2Deg "<<r.miss;
        cout<<"\n";
    }
    cout<<"Rows "<<total<<"\n";
    for(auto &[key,r]:stats){
        assert(r.visited==r.dropped+r.blocked+r.arrived+r.cutoff+r.otherTurn);
        cout<<key<<" rows "<<r.visited<<" first1014 "<<r.arrived
            <<" other "<<r.otherTurn<<" air "<<r.dropped<<" unsupported "<<r.blocked<<" cutoff "<<r.cutoff
            <<" largest drop "<<setprecision(9)<<r.maximum<<" "<<r.witness<<"\n";
    }
}
