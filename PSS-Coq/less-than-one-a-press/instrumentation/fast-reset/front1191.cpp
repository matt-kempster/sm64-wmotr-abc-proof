// Static first-person deceleration trajectories. See front1191.md.
#include "pair1198.h"

struct Seed {string file; int id,t; M m;};
vector<Seed> load(const string &file) {
    vector<Seed> seeds;
    string row;
    ifstream in(file);assert(in);
    while(getline(in,row)){
        string tag; int j,x,y,u,v;
        Seed s; s.file=file;
        istringstream ss(row);
        if(file.find("fast1001")!=string::npos)ss>>s.file>>s.t>>s.id;
        else if(file.find("lip-walk")!=string::npos)ss>>s.id>>j>>x>>y>>u>>s.t;
        else ss>>s.id>>tag>>j>>x>>y>>u>>v>>s.t;
        auto &m=s.m;
        ss>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
        assert(ss);
        seeds.push_back(s);
    }
    return seeds;
}

struct Record {
    long long count=0;
    double best=1e99;
    Seed s; M m; vector<int> turns; int t;
    void consider(double cost,const Seed &r,const M &v,const vector<int>& w,int sample){
        ++count;
        if(cost>=best)return;
        best=cost;s=r;m=v;turns=w;t=sample;
    }
};
struct Stats {
    long long rows=0,steps=0,stop=0;
    map<string,Record> best;
    map<int,int> feeds;
    long long eligible=0,sweep=0,eligible2=0;
    set<tuple<float,float,float,float>> unique;
    void direct(const Seed& s,const M& entry,int t,const vector<int>& prefix){
        if(abs(entry.s)<307||entry.x<920||entry.x>2200||entry.z< -6150||entry.z> -5300)return;
        eligible++;
        if(!unique.emplace(entry.x,entry.y,entry.z,entry.s).second)return;
        for(int reflecting=0;reflecting<=1;reflecting++){
            if(reflecting&&entry.s>0)continue;
            for(int h=-15040;h<=-13568;h+=16){
                M v=entry;
                v.a=reflecting? -21650-h : s16(h+(v.s<0?32768:0));
                sweep++;
                if(reflecting&&frame(v)!=1189)continue;
                for(int n=1;n<=5 && abs(v.s)>=306.986f;n++){
                    Pair obs;
                    int w=frame(v,obs);
                    if(obs.pair){
                        eligible2++;
                        if(w==-1&&v.x>=919){
                            Seed initial=s;
                            initial.m=entry;initial.t=t;initial.m.a=reflecting?-21650-h:s16(h+(v.s<0?32768:0));
                            best[reflecting?"late1189":"lateDirect"].consider(-abs(v.s),initial,v,prefix,t+n+reflecting);
                        }
                    }
                    if(w)break;
                }
            }
        }
    }
    void late(const Seed &s,const M &entry,int t,const vector<int>& prefix){
        direct(s,entry,t,prefix);
        if(entry.x<0||entry.x>2400||entry.z> -4600 || entry.y> -2000 || entry.y< -2650)return;
        auto v=entry;
        v.a=entry.s<0?-4832:-13376;
        Seed r=s;
        r.m=entry;r.t=t;
        auto turns=prefix;
        turns.push_back(0);
        int progress=entry.s<0?1:0;
        int route[]={1037,1191,1037,1190,1037};
        for(int n=1;n<=21;n++){
            int w=frame(v);
            if(w<0)break;
            if(!w)continue;
            if(w!=route[progress] && !(progress==0&&w==1042))break;
            progress++;
            turns.push_back(w);
            if(progress==2){
                assert(v.a==-7438 && v.s>0);
                best["latePositive"].consider(-v.s,r,v,turns,t+n);
                best["lateNear"].consider(hypot(v.x-1610.98535,v.z+6254.91797),r,v,turns,t+n);
            }
            if(progress==5){
                assert(v.a==-7328&&v.s<0);
                best["lateDone"].consider(v.s,r,v,turns,t+n);
                best["lateEnd"].consider(hypot(v.x-1852.35852,v.z+5645.94482),r,v,turns,t+n);
                break;
            }
        }
    }
    void trace(const Seed& s,bool adjust=false){
        ++rows;
        int previous=0;
        bool hit=false;
        M m=s.m;
        vector<int> turns;
        for(int i=1;abs(m.s)>=280 && i<=115;i++){
            Pair obs;
            int w=frame(m,obs);
            steps++;
            auto save=[&](string name,double cost){best[name].consider(cost,s,m,turns,s.t+i);};
            if(obs.pair)save("pair",-abs(m.s));
            if(w<0)break;
            if(w==1198){stop++;break;}
            if(w)turns.push_back(w);
            if(w==1191){
                feeds[m.s>0?previous:-previous]++;
                save("fastest1191",-abs(m.s));
                if(m.s>0){
                    save("positive1191",-m.s);
                    save("aim1191",abs(int(s16(m.a+7438))));
                    if(m.s>=316)save("fastAim",abs(int(s16(m.a+7438))));
                    if(abs(int(s16(m.a+7438)))<=512)save("within512",-m.s);
                }
                hit=true;
            }
            if(w==1189){
                save("fastest1189",-abs(m.s));
                if(m.s>0)save("aim1189",abs(int(s16(m.a+14322))));
            }
            if(hit && m.x>0 && m.z< -4300){
                double d=hypot(m.x-1852.35852,m.z+5645.94482);
                int da=abs(int(s16(m.a+7328+(m.s>0?32768:0))));
                save("near",d);
                if(abs(m.s)>=316)save("nearFast",d);
                if(d<200)save("aimNear",da);
                if(da<256)save("nearAim",d);
            }
            if(w)previous=w;
            if(adjust)late(s,m,s.t+i,turns);
        }
    }
    void show(){
        printf("rows %lld steps %lld stop1198 %lld\n",rows,steps,stop);
        printf("sweep %lld %zu %lld %lld\n",eligible,unique.size(),sweep,eligible2);
        for(auto [k,n]:feeds)printf("feed %d %d\n",k,n);
        for(auto &[k,v]:best){
            printf("%s n=%lld best=%.9g %s %d %d",k.c_str(),v.count,v.best,v.s.file.c_str(),v.s.id,v.s.t);
            v.s.m.print();printf(" -> %d",v.t);v.m.print();
            printf(" via");for(int w:v.turns)printf(" %d",w);puts("");
        }
        fflush(stdout);
    }
};
int main(int argc,char**argv){
    init();
    if(argc==1){
        for(Seed e:vector<Seed>{
            {"fast",13292,3618,{-5923,-4423.0888671875f,2339.44775390625f,-371.6427001953125f,0,1410}},
            {"fastest",0,3618,{-5903.3623046875f,-4421.9541015625f,2327.543701171875f,-372.7271423339844f,0,1410}},
            {"walk",64,3618,{-6047.86669921875f,-4471.666015625f,2853.57080078125f,-355.1895751953125f,-5673,1585}},
            {"side",588,3627,{-6677.46337890625f,-4572.75732421875f,3918.4169921875f,-361.88385009765625f,-6062,778}},
            {"east",629,3627,{-6644.25146484375f,-4566.64013671875f,3854.98193359375f,-358.3603820800781f,-6978,778}}
        }){
            Stats trial;
            for(int h=-32768;h<=32767;h++){
                e.m.a=h;
                trial.trace(e);
            }
            cout<<e.file<<endl;
            trial.show();
        }
        return 0;
    }
    Stats sidestep,other;
    for(int i=1;i<argc;i++)
        for(auto &s:load(argv[i]))(i==1?sidestep:other).trace(s,true);
    sidestep.show();
    other.show();
}
