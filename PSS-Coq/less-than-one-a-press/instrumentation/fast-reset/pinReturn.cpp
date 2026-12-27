// First upper-road contact and first drop in six JP movement banks.
// Stop at air or unsupported ground. All angles come from the input banks.
#define PSS_PIN_RETURN
#include "turn-drop1191.cpp"

struct TracePin {
    int last=0, stepid=0;
    float rad=0;
    bool pair=false;
    void step(int,float,float,float,int,float,float){last=0;}
    void touch(int q,float r,int id,float,float,float){
        if(!q)return;
        if(last==894 && id==1050 && q==stepid && r==rad)pair=true;
        last=id; stepid=q;rad=r;
    }
};
struct BestPin {
    long long count=0;
    double best=-1e20;
    string data;
    void take(double v, const string &t,long long add=1){
        count+=add;
        if(v>best || (v==best && t<data)){data=t;best=v;}
    }
};

void checkPin(int bank, const vector<Seed>& rows, map<string,BestPin>& all){
    #pragma omp parallel
    {
        map<string,BestPin> local;
        #pragma omp for schedule(dynamic,128)
        for(int i=0;i<int(rows.size());++i){
            auto b=rows[i];M m=b.m;int cur=0,prev=0;
            bool road=false,hit=false;
            for(int t=b.t+1;t<=3795 && fabsf(m.s)>=235;t++){
                TracePin o; int w=frame(m,o);
                if(w < -1)break;
                if(w>0){prev=cur;cur=w;}
                if(m.y<-2024){if(w<0)break;continue;}
                float speed=fabsf(m.s), dx=copysign(1.f,m.s)*sn(m.a), dz=copysign(1.f,m.s)*cs(m.a);
                int a=s16(m.a+(m.s<0?32768:0)); // travel heading with positive magnitude
                auto stat=[&](string tag,double score){
                    auto &r=local[tag];
                    if(score<r.best){++r.count;return;}
                    ostringstream z;
                    z<<setprecision(12)<<bank<<" "<<b.batch<<" "<<b.id<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "<<cur<<" "<<prev<<" "<<w;
                    r.take(score,z.str());
                };
                if(w==894||w==1690)stat("turn"+to_string(w),speed);
                if(o.pair){
                    stat("pair",speed);
                    if(w>=0){
                        stat("stay",speed);
                        if(dz<0)stat("downPair",speed);
                        M u=m; if(frame(u)>=0)stat("next",speed);
                    }
                }
                if(w==-1){
                    float sep=-2;
                    if(m.x<1456)sep=max(sep,-dx);
                    if(m.x>1520)sep=max(sep,dx);
                    if(m.z<-2811)sep=max(sep,-dz);
                    if(m.z>-2750)sep=max(sep,dz);
                    stat("out",-sep);
                    if(speed>=270)stat("out270",-sep);
                    if(dz<0)stat("downAir",speed);
                    if(sep<=.15)stat("possible",speed);
                    if(sep<=.15)stat("special"+to_string(bank)+"-"+to_string(b.batch)+"-"+to_string(b.id),speed);
                    stat("minDrop",-speed);
                    stat("maxDrop",speed);
                    stat("top",m.y);
                    if(dz<0 && dx<0)stat("southwest",speed);
                    if(speed>=295.79f)stat("fastZ",-m.z);
                    if(sep<=.15 && speed>=270)stat("possible270",speed);
                    if(sep<=.15 && dz<0)stat("downPossible",speed);
                    if(speed>=295.79f){
                        assert(m.z > -2750);
                        stat("fastDrop"+to_string(a),speed);
                        stat("fastSigned"+to_string(m.a)+(m.s<0?"rev":"fwd"),speed);
                    }
                    break;
                }
                if(m.f==1541||m.f==1220){
                    if(dx<0 && dz<0)stat("southwestRoad",speed);
                    if(!road)stat("reached",speed);
                    road=true;
                    if(dz<0){
                        stat("downRoad",speed);
                        if(dx<0)stat("goal",speed);
                    }
                    if(speed>=295.79f)stat("road"+to_string(a),speed);
                    if(m.f==1541){
                        if(!hit)stat("1541",speed);
                        hit=true;
                        if(dx<0)stat("west",-dz);
                        if(dx<0 && speed>=270)stat("west270",-dz);
                        if(dx<0 && speed>=295.79f)stat("west296",-dz);
                    }
                }
            }
        }
        #pragma omp critical
        for(auto &v:local)all[v.first].take(v.second.best,v.second.data,v.second.count);
    }
    cerr<<bank<<" "<<rows.size()<<endl;
}
int main(){
    init();map<string,BestPin> all;
    // Reuse the same paths and per-bank row totals as turn-drop1191.
    checkPin(0,inputs(),all);
    checkPin(1,walks("../west1509/bends",100000),all);
    checkPin(2,walks("../west1509/seeds",10000),all);
    checkPin(3,walks("../sweep1184/seeds",0),all);
    checkPin(4,walks("../sweep1184/east-seeds",0),all);
    checkPin(5,walks("../sweep1184/tune-seeds",0),all);
    for(auto &e:all)cout<<e.first<<" "<<e.second.count<<" "<<setprecision(12)<<e.second.best<<" "<<e.second.data<<"\n";
}
