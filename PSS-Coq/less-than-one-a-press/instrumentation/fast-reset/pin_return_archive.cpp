// Use in corner-study alongside the rory_access.cpp output. No emulator edits.
#include "return_bank.h"
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

constexpr float cut = 281.507232666015625f;
constexpr int aim = -24544;
struct Row {
    M m;
    string source;
    int sample, last;
    int travel() const {return s16(m.a + (m.s < 0 ? 32768 : 0));}
};
struct Best {
    float key = INFINITY;
    Row r{};
    void add(float k,const Row &v){if(k<key)key=k,r=v;}
    void show(string title) const {
        if(!isfinite(key))return;
        cout<<title<<" "<<key<<" "<<r.source<<" t "<<r.sample<<" last "<<r.last;
        cout<<" XYZ "<<r.m.x<<" "<<r.m.y<<" "<<r.m.z<<" speed "<<r.m.s
            <<" face "<<r.m.a<<" travel "<<r.travel()<<" floor "<<r.m.f<<"\n";
    }
};

struct Stats {
    int total=0, fast=0, down=0, westdown=0, fastdown=0;
    int eligible=0, pair=0, hold=0, positive=0;
    Best high, gap, posgap, facegap, closest, active, longest;
    vector<Row> candidates;
    void inspect(Row r, bool ground) {
        const M &m=r.m;
        total++;
        if(cs(r.travel())<0) {
            down++;
            westdown+=sn(r.travel())<0;
            high.add(-fabsf(m.s),r);
        }
        if(fabsf(m.s)>=cut) {
            if(ground)candidates.push_back(r);
            fast++;
            fastdown+=cs(r.travel())<0;
            gap.add(abs(int(s16(r.travel()-aim))),r);
            if(m.s>0)posgap.add(abs(int(s16(r.travel()-aim))),r);
            facegap.add(abs(int(s16(m.a-aim))),r);
            closest.add(hypotf(m.x-1652,m.z+2614),r);
        }
        if(!ground || sn(m.a)>=0 || cs(m.a)>=0)return;
        // Counterfactual only. Retain the observed facing and position. Grant
        // braking and a positive sign without charging a frame or speed.
        M test=m;
        test.s=fabsf(test.s);
        eligible++;positive+=m.s>0;
        Pin p;
        int steps=0;
        do {
            p.last=0; // never count across updates
            if(update(test,p))break;
            steps++;
            if(test.s>=315.1f && test.f==1541 && test.x>1478 &&
               test.x<1481 && test.z<-2785 && p.pairs) {hold++;break;}
        }while(steps<1024 && test.s<315.1f);
        if(p.pairs){pair++;active.add(-fabsf(m.s),r);}
        longest.add(-steps,r);
    }
    void show(string name) const {
        cout<<name<<" rows "<<total<<" down "<<down<<" westdown "<<westdown
            <<" fast "<<fast<<" fastdown "<<fastdown<<"\n";
        high.show("fastest downhill (negated magnitude)");
        gap.show("nearest fast travel");posgap.show("nearest fast positive travel");
        facegap.show("nearest fast facing");closest.show("nearest fast XYZ by XZ");
        if(eligible) {
            cout<<"grant "<<eligible<<" originally positive "<<positive
                <<" paired "<<pair<<" held "<<hold<<"\n";
            active.show("fastest granting pair (negated magnitude)");
            longest.show("most successful braking updates (negated)");
        }
    }
};
// As a steering diagnostic, grant the braking action and positive sign at
// the observed speed magnitude. Keep the position fixed and try one exact
// representative of every west/downhill sine-table bin. Wall checks also use
// the full facing, so these are specific facings, not whole-bin theorems.
static void steer(vector<Row> &rows){
    auto key=[](const Row &r){const M &m=r.m;return make_tuple(m.x,m.y,m.z,m.s,m.a,m.f);};
    stable_sort(rows.begin(),rows.end(),[&](const Row &a,const Row &b){return key(a)<key(b);});
    rows.erase(unique(rows.begin(),rows.end(),[&](const Row &a,const Row &b){return key(a)==key(b);}),rows.end());
    cout<<"distinct fast poses "<<rows.size()<<endl;
    int starts=0,hits=0,positive=0,sameAim=0;
    Best fromPos,fromNeg,fromTravel;
    #pragma omp parallel for schedule(dynamic,32) reduction(+:starts,hits,positive,sameAim)
    for(int i=0;i<int(rows.size());i++){
        const Row &r=rows[i];
        bool ok=false;
        for(int yaw=-32752;yaw<-16384;yaw+=16){
            M m=r.m;
            m.s=fabsf(m.s);m.a=yaw;
            int n=trial(m,315.1f);
            if(n<=0 || m.f!=1541 || m.x<=1478 || m.x>=1481 || m.z>=-2785 || m.s<315.1f)continue;
            ok=true;
            hits++;positive+=r.m.s>0;sameAim+=yaw==aim;
            int face=abs(int(s16(yaw-r.m.a)));
            int travel=abs(int(s16(yaw-r.travel())));
            #pragma omp critical
            {
                Row w=r;w.source+=" -> "+to_string(yaw)+" in "+to_string(n);
                (r.m.s>0?fromPos:fromNeg).add(face,w);
                fromTravel.add(travel,w);
            }
        }
        starts+=ok;
    }
    cout<<"grant and steer starts "<<starts<<" hits "<<hits<<" originally positive "<<positive
        <<" exact reference yaw "<<sameAim<<"\n";
    fromPos.show("minimum positive facing change");
    fromNeg.show("minimum negative facing change plus sign flip");
    fromTravel.show("minimum travel change");
}
int main(){
    init();cout<<setprecision(11);
    ifstream pins("../rory-access/pins");assert(pins);
    Stats road, air;
    string line;
    while(getline(pins,line)){
        Row r{}; M &m=r.m; int batch,id,w,prev,travel,d,f,l,u;
        istringstream in(line);
        in>>batch>>id>>r.sample>>w>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f
          >>prev>>travel>>d>>f>>l>>u;
        assert(in && r.travel()==travel);
        int wall;while(in>>wall)r.last=wall;
        r.source=to_string(batch)+"/"+to_string(id);
        if(w>=0 && deck(m.f))road.inspect(r,true);
        if(w==-1)air.inspect(r,false);
    }
    assert(road.total && air.total);
    road.show("rory_access road");air.show("rory_access drops");cout<<flush;
    // Independent collection of archived controller states. Apply the
    // supported first-person deceleration model until the first departure.
    auto rows=readStarts();
    cout<<"return_bank starts "<<rows.size()<<endl;
    Stats bank,drops;
    for(const Record &b:rows){
        M m=b.m;int last=0;
        for(int t=b.t+1;t<=3795 && fabsf(m.s)>=240;t++){
            bool before=deck(m.f);int w=frame(m);
            if(w<=-2)break;
            if(w>0)last=w;
            if(w==-1){
                if(before || (abs(m.x-1998)<820 && abs(m.z+2315)<740))
                    drops.inspect({m,b.src+"/"+to_string(b.id),t,last},false);
                break;
            }
            if(deck(m.f))bank.inspect({m,b.src+"/"+to_string(b.id),t,last},true);
        }
    }
    bank.show("return_bank road");drops.show("return_bank drops");
    road.candidates.insert(road.candidates.end(),bank.candidates.begin(),bank.candidates.end());
    steer(road.candidates);
}
