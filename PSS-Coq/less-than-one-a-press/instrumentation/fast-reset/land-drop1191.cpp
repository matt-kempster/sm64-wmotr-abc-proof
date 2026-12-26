// Screen freefall continuations from turn-drop1191.cpp's projected walks.
// This static approximation ignores ledge grabs, ceilings, etc.
// Check every positive claim with controller input in the game.
#include "../late-1042/search/motion.h"

// Follow speed through the entire fall, including landings well below
// the box-star approach. Stop before a wall knockback, an unsupported
// out-of-map update, or a death-plane landing.
struct Descent : Quiet {
    int ticks=0;
    int trace(M& p,int first,int rest){
        float vy=0;
        for(ticks=1;ticks<=49;ticks++){
            wall(p.x,p.y+60,p.z,50,0,*this);
            wall(p.x,p.y+30,p.z,24,0,*this);
            int a=ticks<=3?first:rest;
            p.s+=(p.s<0?.35f:-.35f);
            if(a>=0)p.s+=cs(a)*1.5f;
            p.s+=p.s<0?2.f:-1.f;
            float side=a<0?0:sn(a)*10.f;
            float vx=p.s*sn(p.a)+side*cs(p.a),vz=p.s*cs(p.a)-side*sn(p.a);
            bool knock=false;
            for(int q=1;q<=4;q++){
                p.x+=vx*.25f;p.y+=vy*.25f;p.z+=vz*.25f;
                int up=wall(p.x,p.y+150,p.z,50,q,*this);
                wall(p.x,p.y+30,p.z,50,q,*this);
                float h=0;
                p.f=floorAt(p.x,p.y,p.z,h);
                if(!p.f)return -1;
                if(p.y<=h){p.y=h;return p.f;}
                if(up&&abs(int(s16(ts[up].ang-p.a)))>0x6000)knock=true;
            }
            if(knock||p.y<-4590)return -2;
            vy=max(-75.f,vy-4.f);
        }
        return 0;
    }
};

struct Source {
    int bank,prefix,stick,t;
    M drop;
    int previous,last,penultimate,quarter,hit1191,hit1190;
};
bool read(Source &r){
    auto &m=r.drop;
    return bool(cin>>r.bank>>r.prefix>>r.stick>>r.t
        >>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>r.previous
        >>r.last>>r.penultimate>>r.quarter>>r.hit1191>>r.hit1190);
}

int main(int argc,char **argv){
    init();
    int count=argc>1?stoi(argv[1]):8;
    assert(count>0&&65536%count==0);
    vector<int> angles={-1};
    for(int i=0;i<count;i++)angles.push_back(i*65536/count);
    Source r;
    vector<Source> all;
    set<tuple<float,float,float,float,int,int>> seen;
    int n=0;
    while(read(r)){
        n++;
        M p=r.drop;
        if(seen.emplace(p.x,p.y,p.z,p.s,p.a,p.f).second)all.push_back(r);
    }
    assert(cin.eof());
    long long hits=0,attempts=0,early=0,other=0;
    float highest=-10000;
    int any=0;
    #pragma omp parallel reduction(+:hits,attempts,early,any,other) reduction(max:highest)
    {
        ostringstream out;
        out<<setprecision(10);
        #pragma omp for schedule(dynamic,128)
        for(size_t i=0;i<all.size();++i){
            Source u=all[i];
            map<int,float> best;
            for(int a:angles)for(int b:angles){
                M p=u.drop;
                Descent f;
                int id=f.trace(p,a,b);
                attempts++;
                if(id>0){
                    hits++;
                    highest=max(highest,p.y);
                    if(u.last!=1190||u.penultimate!=1037)other++;
                    auto &s=best[id];
                    if(fabs(p.s)>s){
                        s=fabs(p.s);
                        out<<u.bank<<" "<<u.prefix<<" "<<u.stick<<" "<<u.t<<" "
                           <<a<<" "<<b<<" "<<f.ticks<<" "<<id<<" "<<p.x<<" "
                           <<p.y<<" "<<p.z<<" "<<p.s<<" "<<p.a<<" "<<u.previous<<" "
                           <<u.last<<" "<<u.penultimate<<" "<<u.hit1191<<" "<<u.hit1190<<"\n";
                    }
                }
                // b starts on tick four. Skip identical shorter continuations.
                if(f.ticks<=3){early++;break;}
            }
            if(!best.empty())any++;
            if(out.tellp()>250000){
                #pragma omp critical
                cout<<out.str();
                out.str("");out.clear();
            }
        }
        #pragma omp critical
        cout<<out.str();
    }
    cerr<<"rows "<<n<<" distinct "<<all.size()<<" trials "<<attempts<<" short "<<early
        <<" landed "<<hits<<" source poses landing "<<any<<" other final turns "<<other
        <<" highest Y "<<setprecision(10)<<highest<<"\n";
}
