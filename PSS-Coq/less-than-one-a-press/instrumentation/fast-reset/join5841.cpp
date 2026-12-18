// Follow the 543 geometric targets and controller-origin alternatives to 1191.
// Probe steering after 1191 independently. See join5841.md for the scope.
#include "pair1198.h"

const int order[]={770,779,770,1130,1139,997,1198,1191};
struct Row {
    int id,a,z;
    M m;
};
struct Probe {
    int turn=0,air=0,good=0,hit=0,through=0;
    float low=1000;
    int yaw=0;
    M end{};
    void check(M m,int a,float mag,bool immediate){
        m.a=a;m.s=-mag;
        int first=0;
        for(int j=0;j<6;j++){
            Pair obs;
            int w=frame(m,obs);
            if(!j){
                first=w==1189||w==1190;
                turn+=first;
                if(immediate&&!first)return;
            }
            if(obs.pair){
                hit++;
                if(w==-1){
                    air++;
                    if(m.x>=919&&m.s>0){
                        good++;
                        through+=first;
                        if(mag<low)low=mag,yaw=a,end=m;
                    }
                }
                return;
            }
            if(w<0)return;
        }
    }
};
void examine(string name,vector<Row> rows){
    using Key=tuple<float,float,float,float,int>;
    cout<<name<<" at 1191 "<<rows.size()<<endl;
    for(int step=0;step<=5;step++){
        map<Key,Row> unique;
        float closest=1e6f;
        Row near{};
        int on=0,natural=0;
        vector<Row> next;
        for(auto r:rows){
            auto &m=r.m;
            on+=m.f==1508;
            unique.emplace(Key{m.x,m.y,m.z,m.s,m.f},r);
            float d=hypot(m.x-1848.67078f,m.z+5646.73535f);
            if(d<closest)closest=d,near=r;
            Pair obs;
            int w=frame(m,obs);
            natural+=obs.pair;
            if(!w)next.push_back(r);
        }
        vector<Row> v;
        for(auto &e:unique)v.push_back(e.second);
        printf("+%d rows %zu on1508 %d naturalNextPair %d closest %.3f row %d a %d z %d",step,rows.size(),on,natural,closest,near.id,near.a,near.z);
        near.m.print();puts("");
        for(int mode:{0,1}){
            vector<Probe> probes(v.size());
            #pragma omp parallel for schedule(dynamic)
            for(int k=0;k<(int)v.size();k++){
                auto m=v[k].m;
                if(!mode)for(int a=-32768;a<32768;a++)probes[k].check(m,a,-m.s,false);
                else for(int i=300*32;i<=321*32;i++)for(int a=-7680;a<=-7104;a+=16)probes[k].check(m,a,i/32.f,true);
            }
            long long cnt=0,hit=0,air=0,good=0,through=0;
            int best=-1;
            for(int i=0;i<(int)v.size();i++){
                auto &p=probes[i];
                cnt+=p.turn;hit+=p.hit;air+=p.air;good+=p.good;through+=p.through;
                if(p.good&&(best<0||p.low<probes[best].low))best=i;
            }
            printf("  %s unique %zu first1189or1190 %lld pair %lld air %lld good %lld through %lld\n",mode?"grid":"aim",v.size(),cnt,hit,air,good,through);
            if(best>=0){
                auto r=v[best];auto p=probes[best];
                printf("  best row %d a %d z %d from",r.id,r.a,r.z);r.m.print();
                printf(" supply -%.9g %d drop",p.low,p.yaw);p.end.print();puts("");
            }
            fflush(stdout);
        }
        rows=move(next);
        if(rows.empty())break;
    }
}
// From the row 8866 arrival after 3676, try every binary32 magnitude
// in [300,315], requiring 1189, three coasts, then the pair and drop.
void fine(){
    for(int a:{-7536}) {
        int good=0;
        for(int i=300*32768;i<=315*32768;i++){
            float speed=-i/32768.f;
            M m{1688.3743896484375f,-2268.253173828125f,-5579.98193359375f,speed,a,1508};
            if(frame(m)!=1189)continue;
            bool coast=true;
            for(int t=0;t<3;t++)if(frame(m)!=0){coast=false;break;}
            if(!coast)continue;
            Pair obs;
            if(frame(m,obs)==-1&&obs.pair&&m.s>0&&m.x>=919) {
                if(!good){assert(speed==-314.37835693359375f);printf("first %.9g to",speed);m.print();puts("");}
                good++;
            }
        }
        assert(good==3198);
        printf("yaw %d total %d good %d\n",a,15*32768+1,good);
    }
}
int main(int argc,char**argv){
    init();
    fine();
    vector<Row> targets;
    for(int a=-5855;a<=-5841;a++)for(int z=2015;z<=(a<=-5847?2049:2052);z++){
        M m{-5895,0,float(z),356.783844f,s16(-32768-a),0};
        m.f=floorAt(m.x,-4100,m.z,m.y);
        int k=1;
        for(int j=1;j<=54;j++){
            int w=frame(m);
            if(w){assert(k<8&&w==order[k]);k++;}
            if(j==5||j==10||j==54)assert(w==(j==5?779:j==10?770:1191));
        }
        assert(k==8&&m.s==-302.783844f);
        targets.push_back({int(targets.size())+1,a,z,m});
    }
    assert(targets.size()==543);
    examine("543",targets);
    for(int i=1;i<argc;i++){
        ifstream f(argv[i]);assert(f);
        string line;int n=0,same=0,fast=0,both=0;
        vector<Row> alternatives;
        while(getline(f,line)){
            n++;istringstream s(line);M m{};
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;assert(s);
            int a=m.a;
            vector<int> walls,steps;
            for(int j=1;j<=78;j++){
                int w=frame(m);
                if(w<0)break;
                if(!w)continue;
                walls.push_back(w);steps.push_back(j);
                if(w==1191||walls.size()==16)break;
            }
            bool goal=walls.size()==8&&equal(walls.begin(),walls.end(),order);
            same+=goal;
            if(walls.size()<3||!equal(walls.begin(),walls.begin()+3,order)||
                steps[1]-steps[0]!=5||steps[2]-steps[1]!=5)continue;
            fast++;both+=goal;
            if(walls.back()==1191&&m.s<0)alternatives.push_back({n,a,0,m});
        }
        printf("%s rows %d order %d fast %d both %d\n",argv[i],n,same,fast,both);
        if(!alternatives.empty())examine(argv[i],alternatives);
    }
}
