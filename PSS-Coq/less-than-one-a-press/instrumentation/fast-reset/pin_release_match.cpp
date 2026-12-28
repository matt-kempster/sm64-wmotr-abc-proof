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

// Work backward from each successful six-field brake comparison.
// At fixed n there is only one entry speed within the checked band.
// Positions remain a finite sample, with no claim of reaching them.
struct Exit { int kind; M pose; };
void compareExits(const vector<pair<Ref,M>>& ends) {
    vector<Exit> exits;
    auto place=[&](int kind,float x,float z){
        M m{x,0,z,0,0,0};m.f=floorAt(x,-1800,z,m.y);
        if(deck(m.f))exits.push_back({kind,m});
    };
    for(int j=0;j<=204;j++)place(0,2225,-1719+j*.25f);
    for(int j=0;j<=200;j++)place(1,2225+j*.25f,-1769);
    for(int j=0;j<=100;j++)place(2,1456-j*.125f,-2760);
    // Grant fourth-quarter turns with no predecessor, keeping the
    // resulting supported poses after both queries.
    for(int i=0;i<=202;i++)for(int j=0;j<=100;j++){
        M m{1405.5f+i*.5f,-1941.7073975f,-2810-j*.5f,0,0,0};
        Pin p;
        wall(m.x,m.y+30,m.z,24,4,p);
        int u=wall(m.x,m.y+60,m.z,50,4,p);
        if(u==1050||u==1048)place(p.pairs?4:3,m.x,m.z);
    }
    // Counterfactual displacement from (1456,-2760). Include points
    // only on the strip. Rank by Euclidean distance to the last exit.
    for(int x=0;x<=50;x++)for(int z=0;z<=50;z++)place(5,1456+x,-2760-z);
    for(int kind=0;kind<6;kind++){
        vector<M> poses;
        for(auto &e:exits)if(e.kind==kind)poses.push_back(e.pose);
        long long tried=0,first=0,success=0,inside=0;
        float lowZ=1e9f,highZ=-1e9f;
        printf("kind %d grants %d\n",kind,int(poses.size()));
        for(auto entry:ends) {
            auto [r,target]=entry;
            int key=indexOf(target.s),nmax=(key-280*units)/gain;
            int wins=0,updates=0;
            M best{};
            float dist=1e9;
            #pragma omp parallel for num_threads(3) schedule(dynamic) reduction(+:tried,first,wins,inside) reduction(min:lowZ) reduction(max:highZ)
            for(int n=1;n<=nmax;n++){
                for(auto a:poses){
                    a.a=target.a;a.s=float(key-n*gain)/units;
                    M b=a;tried++;int k=0;
                    while(k<n){Pin p;if(update(b,p))break;k++;}
                    first+=k>0;
                    if(k!=n)continue;
                    assert(b.s==target.s);
                    if(tie(b.x,b.y,b.z,b.f,b.a)!=tie(target.x,target.y,target.z,target.f,target.a))continue;
                    wins++;
                    lowZ=min(lowZ,a.z);highZ=max(highZ,a.z);
                    inside+=a.x>=1456&&a.x<=1506&&a.z>=-2801&&a.z<=-2777;
                    float d=(a.x-1456)*(a.x-1456)+(a.z+2760)*(a.z+2760);
                    #pragma omp critical
                    if(tie(d,n,a.x,a.z)<tie(dist,updates,best.x,best.z)){
                        dist=d;updates=n;best=a;
                    }
                }
            }
            success+=wins;
            if(wins){
                printf(" %s %d matches %d best d %.8f %d steps",r.name,r.count,wins,sqrtf(dist),updates);
                best.print();puts("");
            }
        }
        printf("kind %d tried %lld passed first %lld matched %lld\n",kind,tried,first,success);
        if(success)printf("Z %.9g..%.9g in proved rectangle %lld\n",lowZ,highZ,inside);
        if(kind<5)assert(success==0);
        else assert(success==1035807);
        fflush(stdout);
    }
}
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
    vector<pair<Ref,M>> ends;
    for(auto r:refs){
        M m = r.initial;
        for(int j=0;j<r.count;j++){
            Pin p;
            assert(update(m,p)==0);
        }
        int key=indexOf(m.s);
        ends.push_back({r,m});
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
    for(auto [x,s,a,n,k] : {make_tuple(1464,315.107086181640625f,-24075,1,1),
                           make_tuple(1460,301.6285400390625f,-24368,43,9)}) {
        M m{float(x),0,-2782,s,a,0};
        m.f=floorAt(m.x,-1900,m.z,m.y);
        printf("entry");m.print();
        printf(" sin %.12g cos %.12g\n",sn(a),cs(a));
        int paired=0;
        for(int j=0;j<n;j++){
            Pin p;p.loud=j==0;
            assert(!update(m,p));paired+=p.pairs;
        }
        M t=ends.at(k).second;
        assert(tie(m.x,m.y,m.z,m.f,m.s,m.a)==tie(t.x,t.y,t.z,t.f,t.s,t.a));
        printf("after %d updates %d pairs",n,paired);m.print();puts("");
    }
    compareExits(ends);
}
