// Finite JP ground checks from fast1205 and bend-inputs sidestep rows.
// Run inside corner-study after fast1001.py --rows. See fast1001.md.
#include "pair1198.h"

struct Seed {
    string file;
    int t, id;
    M m;
    void print() const {
        printf(" %s %d @%d",file.c_str(),id,t);
        m.print();
        puts("");
    }
};

struct Stats {
    int rows=0, contacts=0, through=0, pairCount=0;
    int next=0;
    float best=0, closest=1e6f, minimumZ=1e6f;
    Seed bestRow{}, nearRow{}, lowRow{};
    map<int,int> turns;
    set<tuple<float,float,float>> seen;
    vector<Seed> approach;
    void record(Seed r) {
        rows++;
        int prev=0, penultimate=0;
        for(int step=1;step<=95;step++) {
            auto &m=r.m;
            Pair obs;
            int w=frame(m,obs);
            r.t++;
            pairCount+=obs.pair;
            if(w<0)break;
            if(!prev&&!w) {
                if(r.t==3618&&m.s<=-368.75f) {
                    float d=hypot(m.x+5939.36962890625,m.z-2256);
                    if(d<closest)closest=d,nearRow=r;
                    if(m.z<minimumZ)minimumZ=m.z,lowRow=r;
                }
                if(step<=15&&m.a==0&&m.z<=3010&&m.z>=1650&&m.s<=-366
                    &&seen.emplace(m.x,m.z,m.s).second)approach.push_back(r);
            }
            if(!w)continue;
            if(!prev)turns[w]++;
            if(w==1001) {
                contacts++;
                if(m.s<best)best=m.s,bestRow=r;
            }
            if(prev==1001&&w==1198)next++;
            if(penultimate==1001&&prev==1198&&w==1191)through++;
            penultimate=prev;
            prev=w;
        }
    }
    void show() const {
        printf("starts %d turns_1001 %d followed_by_1198 %d through_1191 %d pair %d\n",
               rows,contacts,next,through,pairCount);
        for(auto [wall,n]:turns)printf("first %d %d\n",wall,n);
        printf("fastest negative 1001");bestRow.print();
        printf("closest at 3618 %.6f",closest);nearRow.print();
        printf("lowest Z at 3618");lowRow.print();
        printf("distinct starts for supplied yaw %zu\n",approach.size());
    }
};

void search(const vector<Seed>& v,int lo,int hi,int stride,int yawStep) {
    long long turns=0, merged=0, five=0, mid=0, orders=0, drops=0;
    for(int a=lo;a<=hi;a+=stride) {
        vector<M> starts;
        set<tuple<float,float,float>> used;
        for(auto &r:v) {
            M p=r.m;
            p.a=a;
            if(frame(p)!=770)continue;
            turns++;
            // Forward speed, heading and X after this turn are fixed by the
            // chosen speed, heading and wall. Requery floor on the next step.
            assert(p.x==-5895&&p.a==s16(-32768-a));
            if(used.emplace(p.z,p.s,p.y).second)starts.push_back(p);
        }
        merged+=starts.size();
        long long num=0;
        #pragma omp parallel for schedule(dynamic,128) reduction(+:five,mid,orders,num)
        for(int i=0;i<int(starts.size());i++) {
            M m=starts[i];
            int path[]={779,770,1130,1139,1001,1198,1191};
            int j=0;
            for(int n=1;n<=60;n++) {
                int w=frame(m);
                if(!w)continue;
                if(w!=path[j++])break;
                if(w==1139)five++;
                if(w==1001)mid++;
                if(w!=1191)continue;
                orders++;
                for(int k=1;k<=4;k++) {
                    if(frame(m))break;
                    if(m.f!=1508)continue;
                    for(int yaw=-7872;yaw<=-6976;yaw+=yawStep) {
                        M q=m;
                        q.a=yaw;
                        if(frame(q)!=1189)continue;
                        if(frame(q)||frame(q)||frame(q))continue;
                        Pair obs;
                        if(frame(q,obs)==-1&&obs.pair&&q.s>0&&q.x>=919)num++;
                    }
                }
                break;
            }
        }
        if(num)printf("yaw %d candidates %lld\n",a,num);
        drops+=num;
        fflush(stdout);
    }
    printf("trials %zu 770 %lld merged %lld 1139 %lld 1001 %lld 1191 %lld drops %lld\n",
           v.size()*(1+(hi-lo)/stride),turns,merged,five,mid,orders,drops);
    fflush(stdout);
}

int main(int argc,char**argv) {
    assert(argc==2);
    init();
    ifstream in(argv[1]);assert(in);
    Stats stats;
    Seed r;
    while(in>>r.file>>r.t>>r.id>>r.m.x>>r.m.y>>r.m.z>>r.m.s>>r.m.a>>r.m.f)
        stats.record(r);
    assert(in.eof()&&stats.rows>0);
    stats.show();
    search(stats.approach,-5824,-5504,8,16);
    search(stats.approach,-5679,-5656,1,1);
}
