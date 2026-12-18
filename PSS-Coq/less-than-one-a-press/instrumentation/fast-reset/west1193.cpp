// Search delayed C-up walks after the fast44 neutral landing.
// Screen only. Replay the selected raw inputs with west1193.py.
#include "pair1198.h"

struct Key {int x,y,d,mask;float rear;};
struct Result {
    float score=1e9;
    Key key;
    M state;
    int t;
    vector<int> turns;
    long long count=0;
};
map<string,Result> best;
long long paths=0;

struct Contacts:Pair {
    bool pushed1189=false;
    void touch(int q,float r,int id,float x,float z,float y){
        pushed1189 |= id==1189;
        Pair::touch(q,r,id,x,z,y);
    }
};

void follow(Key k,float v){
    M m{k.rear,-4587,6475,v,0,1795};
    ++paths;
    vector<int> turns;
    for(int t=3607+k.d;t<=3705 && fabsf(m.s)>=286;++t){
        if(turns.size()==4 && turns[2]==1200 && turns.back()==1193 && m.a==-24158 && m.s<=-307){
            // A separate diagnostic, never fed back to the controller projection.
            // -7617 and -7616 cover both incoming sine bins for the desired
            // 16 outgoing yaws. Test only the next 1189 turn and four straight updates.
            for(int h:{-7617,-7616}){
                M q=m;
                q.a=h;
                if(frame(q)!=1189)continue;
                auto record=[&](string label,float score){
                    auto &p=best[label];
                    ++p.count;
                    if(score<p.score)p={score,k,q,t,turns,p.count};
                };
                float gap=hypot(q.x-1889.306640625f,q.z+5819.15185546875f);
                record(h==-7617?"assist_exact":"assist_other",gap);
                if(q.s>=312.692138671875f)record("assist_fast",gap);
                for(int j=0;j<4;++j){
                    Pair hit;
                    int w=frame(q,hit);
                    if(hit.pair)record("assist_pair",gap);
                    if(w)break;
                }
            }
        }
        Contacts obs;
        int w=frame(m,obs);
        auto save=[&](string label,float score){
            auto &p=best[label];
            ++p.count;
            if(score<p.score)p={score,k,m,t,turns,p.count};
        };
        if(obs.pair)save("pair",-fabsf(m.s));
        if(w<0)break;
        if(obs.pushed1189 && turns.size()==4 && turns.back()==1193 && !w) {
            save("glance",-fabsf(m.s));
            save("closest",hypot(m.x-1889.306640625f,m.z+5819.15185546875f));
        }
        if(!w)continue;
        int last=turns.empty()?0:turns.back();
        turns.push_back(w);
        if(w==1200)save("1200",-fabsf(m.s));
        if(last==1200)save("after1200_"+to_string(w),-fabsf(m.s));
        if(last==1193||last==1192||last==1194||last==1191)
            save(to_string(last)+"_"+to_string(w),-fabsf(m.s));
        if(w==1189||w==1190){
            string id=to_string(w)+(m.s>0?"+":"-");
            save(id,-fabsf(m.s));
            if(m.s>0)save(id+"yaw",abs(int(s16(m.a+14033))));
        }
    }
}

void walk(int a,int b,float x,float v,int h,int d,int mask){
    if(d>=4 && x<-6200 && x>=-7200)follow({a,b,d,mask,x},v);
    if(d>=9)return;
    v+=1.1f;
    for(int east=0;east<2;++east){
        int next=h+(east?2048:-2048);
        if(next < -32768-12288 || next > -32768+6144)continue;
        float end=x,dx=v*sn(next)*.25f;
        for(int j=0;j<4;++j)end+=dx;
        if(end>=-7200 && end<=-5690)walk(a,b,end,v,next,d+1,mask|(east<<d));
    }
}

// Separately supply one facing after a measured update, keeping signed speed.
void angles(){
    int index,t;
    M start;
    long long trials=0,pairs=0,west=0,good=0;
    int bestDelta=65536;
    while(cin>>index>>t>>start.x>>start.y>>start.z>>start.s>>start.a>>start.f){
        for(int yaw=-32768;yaw<32768;++yaw){
            M m=start;
            m.a=yaw;
            ++trials;
            for(int n=t+1;n<=t+24 && fabsf(m.s)>=306;++n){
                Pair obs;
                int w=frame(m,obs);
                if(obs.pair){
                    if(++pairs<=5)cout<<"pair "<<index<<" "<<t<<" "<<yaw<<" "<<n<<" "<<w<<" "<<m.s<<" "<<m.x<<" "<<m.z<<"\n";
                    break;
                }
                if(w<0)break;
                if(w==1189 && m.s>=306 && sn(m.a)<0 && cs(m.a)>0){
                    ++west;
                    bestDelta=min(bestDelta,abs(int(s16(m.a+14033))));
                    if(m.a>=-14048 && m.a<=-14033){
                        ++good;
                        if(m.a==-14033)cout<<setprecision(10)<<"heading "<<index<<" "<<t<<" "<<yaw<<" "<<n<<" "<<m.s<<" "<<m.x<<" "<<m.z<<"\n";
                    }
                }
            }
        }
    }
    cout<<"supplied "<<trials<<" pairs "<<pairs<<" west "<<west<<" delta "<<bestDelta<<" bin "<<good<<"\n";
}

int main(int argc,char** argv){
    init();
    if(argc==2 && string(argv[1])=="angles"){angles();return 0;}
    int a,b,cam,f;
    float x,y,z,v;
    while(cin>>a>>b>>x>>y>>z>>v>>cam>>f){
        assert(y==-4587&&z==6475&&f==1795);
        walk(a,b,x,v,-32768,0,0);
    }
    cerr<<paths<<" projected walks\n";
    cout<<setprecision(10);
    for(auto &[label,p]:best){
        auto k=p.key;
        cout<<label<<" "<<p.count<<" "<<k.x<<" "<<k.y<<" "<<k.d<<" "<<k.mask<<" "<<k.rear<<" "<<p.t<<" "<<p.state.s<<" "<<p.state.a<<" "<<p.state.x<<" "<<p.state.z;
        for(int w:p.turns)cout<<" "<<w;
        cout<<"\n";
    }
}
