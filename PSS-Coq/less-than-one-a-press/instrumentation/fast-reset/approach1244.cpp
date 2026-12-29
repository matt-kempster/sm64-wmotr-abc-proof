// Can the 3711 approach supply an immediate downhill slide on 1244?
#define PSS_PIN_RETURN
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "turn-drop1191.cpp"
#pragma GCC diagnostic pop

#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
namespace approach {
// Targets and relaxations are documented in approach1244.md.
bool fresh(M &m){
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    float h;
    m.f=floorAt(m.x,m.y,m.z,h);
    return m.f;
}
// Initial body checks have already been applied. Leave any missing
// floor or blocked ceiling unresolved in the movement variants.
int travel(M &m,bool reflect=true){
    int f=m.f,w=0;
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
    for(int q=1;q<=4;q++){
        float x=m.x+ts[f].y*(vx*.25f),z=m.z+ts[f].y*(vz*.25f);
        wall(x,m.y+30,z,24,q);w=wall(x,m.y+60,z,50,q);
        float h;
        f=floorAt(x,m.y,z,h);
        if(!f)return -2;
        bool off=m.y>h+100.f;
        if((off?m.y:h)+160.f>=ceiling(x,z,h))return -2;
        m.x=x;m.z=z;m.f=f;
        if(off)return -1;
        m.y=h;
    }
    if(w){
        int d=abs(int(s16(ts[w].ang-m.a)));
        if(d<0x2aaa||d>0x5555){
            if(!reflect)return -3;
            m.a=s16(2*ts[w].ang-m.a);m.s=-m.s;
            return w;
        }
    }
    return 0;
}
struct Best{
    int count=0,k=0,t=0,yaw=0;
    float score=0;
    M m{};
    void add(int when,int at,int a,M p,float v){
        count++;
        if(v>score){k=when;t=at;yaw=a;m=p;score=v;}
    }
    void merge(const Best&o){
        int n=count+o.count;
        if(o.score>score)*this=o;
        count=n;
    }
    void print(const char *name)const{
        printf("%s %d best %.9g",name,count,score);
        if(count){printf(" change at %d yaw %d checked at %d",k,yaw,t);m.print();}
        puts("");
    }
};
struct Test{
    long long tried=0,blocked=0,air=0,speed=0;
    Best any,high,butt,forward,above,upper,eligible,negative;
    void run(int k,int a,M m){
        tried++;
        m.a=a;
        for(int t=k;m.s>265||m.s< -265;t++){
            bool reflect=m.f<1782;
            m.s+=m.s>0?-1.f:1.f;
            int w=travel(m,reflect);
            if(w==-1){air++;return;}
            if(w<0||!fresh(m)){blocked++;return;}
            if(m.y< -1432)continue;
            auto &g=ts[m.f];
            bool downhill=abs(int(s16(g.ang-m.a)))<16384;
            float v=abs(m.s);
            float optimistic=v+.25f+10.f*sqrtf(g.x*g.x+g.z*g.z);
            if(m.f==1244){
                any.add(k,t,a,m,v);
                if(m.y>=-1301){
                    high.add(k,t,a,m,v);
                    if(downhill)butt.add(k,t,a,m,v);
                    if(downhill&&m.s>0)forward.add(k,t,a,m,v);
                }
            }
            if(m.y>=-1222){
                above.add(k,t,a,m,v);
                upper.add(k,t,a,m,optimistic);
                if(g.y<.9998477f&&downhill){
                    eligible.add(k,t,a,m,optimistic);
                    if(m.s<0)negative.add(k,t,a,m,optimistic);
                }
            }
        }
        speed++;
    }
    void merge(const Test&o){
        tried+=o.tried;blocked+=o.blocked;air+=o.air;speed+=o.speed;
        any.merge(o.any);high.merge(o.high);butt.merge(o.butt);forward.merge(o.forward);
        above.merge(o.above);upper.merge(o.upper);eligible.merge(o.eligible);negative.merge(o.negative);
    }
    void show()const{
        printf("attempts %lld speed %lld air %lld blocked %lld\n",tried,speed,air,blocked);
        assert(tried==speed+air+blocked);
        any.print("1244");high.print("1244 height");butt.print("1244 facing");forward.print("1244 positive facing");
        above.print("upper raw");upper.print("upper generous");eligible.print("upper facing");negative.print("upper facing negative");
    }
};
// Compare grounded action substitutions only on the five level polls.
// Grant that the player can first clear the camera restriction. Exit
// on the first steep floor, where slide selection takes priority.
void flat(const vector<pair<int,M>>& starts){
    int n=0;
    for(auto [k,m]:starts)if(k>=3706&&k<=3710){
        n++;
        for(float drag:{.4f,.1f}){
            M q=m;
            int t=k;
            while(q.f==1230||q.f==1231){
                assert(ts[q.f].y>=.9998477f&&q.s>48);
                q.s-=drag;
                assert(travel(q,false)==0&&fresh(q));
                t++;
            }
            auto &g=ts[q.f];
            assert(q.f==1244&&t==3711&&q.y< -1301&&abs(int(s16(g.ang-q.a)))>=16384);
            printf("switch t%d drag %.1f before %d",k,drag,t);q.print();puts("");
        }
    }
    assert(n==5);
}
// Airborne comparison from the same level polls. Grant a kick even
// when the previous action could not start it. Check only the first
// landing. An unresolved contact is not a failed controller history.
void kicks(const vector<pair<int,M>>& starts,int initial){
    Best touched,high,down;
    int trials=0,interrupted=0,miss=0;
    for(auto [k,s]:starts)if(k>=3706&&k<=3710)
    for(int yaw=-32768;yaw<32768;yaw+=16){
        trials++;
        M m=s;int vy=initial;
        bool end=false;
        for(int t=k;t<k+18&&!end;t++){
            if(t!=k&&!fresh(m)){interrupted++;end=true;break;}
            float mag=initial==20&&t==k?.5625f:1.f;
            m.s-=.35f;
            m.s+=mag*cs(yaw)*1.5f;
            assert(m.s>32);
            m.s-=1.f;
            float side=mag*sn(yaw)*10.f;
            float vx=m.s*sn(m.a)+side*sn(m.a+16384);
            float vz=m.s*cs(m.a)+side*cs(m.a+16384);
            for(int q=1;q<=4;q++){
                float x=m.x+vx/4.f,y=m.y+vy/4.f,z=m.z+vz/4.f;
                int u=wall(x,y+150,z,50,q),l=wall(x,y+30,z,50,q);
                float h;
                int f=floorAt(x,y,z,h);
                if(!f||max(y,h)+160.f>=ceiling(x,z,h)){
                    interrupted++;end=true;break;
                }
                m.x=x;m.y=max(h,y);m.z=z;m.f=f;
                if(y<=h){
                    touched.add(k,t,yaw,m,m.s);
                    if(m.y>=-1301){
                        high.add(k,t,yaw,m,m.s);
                        if(abs(int(s16(ts[f].ang-m.a)))<16384)down.add(k,t,yaw,m,m.s);
                    }
                    end=true;break;
                }
                int w=u?u:l;
                if(w&&abs(int(s16(ts[w].ang-m.a)))>0x6000){
                    interrupted++;end=true;break;
                }
            }
            vy-=(initial==20?4:2);
        }
        if(!end)miss++;
    }
    assert(trials==interrupted+miss+touched.count);
    printf("kick %d trials %d interrupted %d no landing by 18 %d\n",initial,trials,interrupted,miss);
    touched.print("landed");high.print("landed high");down.print("landed high facing");
}
// Interval wall screen adapted from near_bounce.cpp. Use the whole
// range of query heights before an aligned first rebound from 1244.
struct Range{float l,h;};
Range sub(Range a,Range b){return {a.l-b.h,a.h-b.l};}
Range mul(Range a,float b){return b>=0?Range{a.l*b,a.h*b}:Range{a.h*b,a.l*b};}
bool mayHit(const Tri&t,Range x,Range z){
    Range y{float(max(-1900,t.low)),float(min(-800,t.high))};
    if(y.l>y.h)return false;
    auto a=mul(x,t.x),b=mul(y,t.y),c=mul(z,t.z);
    if(a.l+b.l+c.l+t.o>50||a.h+b.h+c.h+t.o< -50)return false;
    Range p=t.proj?mul(z,-1):x;
    for(int j=0;j<3;j++){
        Range h{t.h[j],t.h[j]},u{t.u[j],t.u[j]};
        auto d=sub(mul(sub(h,y),t.du[j]),mul(sub(u,p),t.dh[j]));
        if(t.pos?d.l>0:d.h<0)return false;
    }
    return true;
}
int project(int z){return clamp(z,780,4380)-clamp(z-1650,0,750);}
void distanceCheck(){
    vector<const Tri*> positive;
    for(auto &t:ts)if(t.id&&fabsf(t.y)<=.01f&&t.z>0&&t.high>=-1900&&t.low<=-800)
        positive.push_back(&t);
    int cells=0,bad=0,lo=8192,hi=-8192;
    for(int x=-8192;x<8192;x+=64)for(int z=-8192;z<8192;z+=16){
        int gain=0;
        for(auto t:positive)if(mayHit(*t,{float(x),float(x+64)},{float(z),float(z+16)}))
            gain+=int(ceil(100.*t->z+.01));
        if(!gain)continue;
        cells++;
        if(z>780&&z<4380){lo=min(lo,z);hi=max(hi,z+16+gain);}
        if(project(z)!=project(z+16+gain))bad++;
    }
    printf("walls %zu cells %d leaks %d middle [%d,%d]\n",positive.size(),cells,bad,lo,hi);
    int z0=-8192,h0=-8192,z1=8192;
    for(auto p:ts[1244].v){z0=max(z0,p.z);h0=max(h0,p.y);}
    for(int id:{1548,1549,1550,1552,1553,1597,1599,1601,1602,1606,1612,1614,1615,1619})
        for(auto p:ts[id].v)z1=min(z1,p.z);
    printf("1244 top %d maximum Z %d, rebound minimum Z %d, net requirement %d\n",h0,z0,z1,project(z1-1)-project(z0+1));
    assert(!bad&&cells&&project(z1-1)-project(z0+1)>7*400);
}
void headings(const vector<pair<int,M>>& starts,int stride){
    for(bool flip:{false,true}){
        Test all;
        vector<Test> partial(starts.size());
        #pragma omp parallel for schedule(dynamic,1) num_threads(3)
        for(int j=0;j<int(starts.size());j++){
            auto [k,m]=starts[j];
            if(flip)m.s=-m.s;
            for(int a=-32768;a<32768;a+=stride)partial[j].run(k,a,m);
        }
        for(auto &o:partial)all.merge(o);
        printf("sign reversal %d\n",flip);all.show();fflush(stdout);
    }
}
}
int main(int argc,char**argv){
    init();
    auto bank=inputs();
    assert(bank.size()==1381711);
    auto b=bank.at(1112010);
    printf("seed %d %d t%d",b.batch,b.id,b.t);b.m.print();puts("");
    indexCeilings();
    vector<pair<int,M>> starts;
    M m=b.m;
    for(int t=b.t+1;t<=3730;t++){
        M other=m;assert(approach::fresh(other));
        if(t<=3711)starts.emplace_back(t,other);
        bool reflect=other.f<1782;
        other.s+=other.s<0?1.f:-1.f;
        int alt=approach::travel(other,reflect);
        int w=frame(m);
        assert(alt==w&&other.x==m.x&&other.z==m.z&&other.a==m.a&&other.s==m.s&&other.y==m.y);
        if(w||t>=3692){
            printf("t%d wall%d",t,w);m.print();
            printf(" vx %.9g vz %.9g\n",m.s*sn(m.a),m.s*cs(m.a));
        }
        if(w<0)break;
    }
    assert(starts.size()==84);
    approach::flat(starts);
    approach::kicks(starts,20);
    approach::kicks(starts,12);
    approach::distanceCheck();
    fflush(stdout);
    if(argc>1){assert(argc==2&&string(argv[1])=="--full");approach::headings(starts,1);}
}
