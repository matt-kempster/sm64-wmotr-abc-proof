// Exact speed screen for matching published local braking comparisons.
// No game execution. Assumes only whole-unit losses then fixed road braking.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

constexpr int units = 32768;
constexpr int gain = 4135;
int indexOf(float speed){
    int i = int(speed * units);
    assert(float(i) / units == speed);
    return i;
}
struct Ref { const char *name; M initial; int count; };
int main(){
    init();
    for(int floor : {1220,1541}){
        for(int i=280*units; i<=317*units; i++){
            float s = float(i)/units;
            s -= .4f;
            s += 5.3f*fabsf(ts[floor].z);
            assert(indexOf(s)==i+gain);
        }
    }
    vector<Ref> refs;
    for(int k : {153,154,155,156,157,162}) refs.push_back({"Rory",start(295.8f),k});
    refs.push_back({"fast",start(295.7f),154});
    refs.push_back({"edge",start(295.651214600f),155});
    refs.push_back({"short",{1974.76855f,-1895.61133f,-2315.96265f,290,-24272,1541},154});
    refs.push_back({"turn",{1966.60266f,-1895.5116f,-2314.60107f,288,-24368,1541},151});
    set<int> residues;
    vector<int> targets;
    for(auto r:refs){
        M m = r.initial;
        for(int j=0;j<r.count;j++){
            Pin p;
            assert(update(m,p)==0);
        }
        int key=indexOf(m.s);
        assert(key==indexOf(r.initial.s)+gain*r.count);
        residues.insert(key%gain);
        targets.push_back(key);
        printf("%s %d mod %d",r.name,r.count,key%gain);m.print();puts("");
    }
    assert(residues==set<int>({334,490,1114,1193,3729}));
    for(float v:{296.88592529296875f,296.8771667480469f,302.3434753417969f,294.689056396484375f,304.923675537109375f}){
        int best=INT_MAX,drop=-1,target=-1,k=0;
        for(int t=0;v-t>=280;t++){
            int i=indexOf(v-t);
            assert(!residues.count(i%gain));
            for(int j=0;j<int(targets.size());j++){
                int m=max(0,int(round(double(targets[j]-i)/gain)));
                int gap=targets[j]-i-m*gain;
                if(abs(gap)<abs(best))best=gap,drop=t,target=j,k=m;
            }
        }
        printf("from %.9f nearest signed gap %d units after %d losses and %d brakes to %s %d\n",
               v,best,drop,k,refs[target].name,refs[target].count);
    }
}
