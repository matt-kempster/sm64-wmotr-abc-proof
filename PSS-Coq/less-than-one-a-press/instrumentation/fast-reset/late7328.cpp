// Single-precision ground checks for the row 13292 late approach.
// See late7328.md. Compile without fast math or FP contraction.
#include "pair1198.h"
static const M start{-5923,-4423.0888671875f,2339.44775390625f,-371.6427001953125f,-5673,1410};
static const M aim{1852.3585205078125f,-2257.219970703125f,-5645.94482421875f,-316.6427001953125f,-7328,1508};

bool glances(int n,int h){
    int diff=abs(int(s16(n-h)));
    return 10922<=diff && diff<=21845;
}
void region(){
    // Same raw triangle box as WallOrders.near. Normal yaws modulo 65536.
    set<int> W;
    int count=0;
    for(auto &t:ts){
        if(!t.id||fabsf(t.y)>.01f)continue;
        auto [x,y,z]=t.v[0];int r=x,b=y,p=z;
        for(auto v:t.v){
            x=min(x,v.x);r=max(r,v.x);y=min(y,v.y);b=max(b,v.y);z=min(z,v.z);p=max(p,v.z);
        }
        if(r<0||x>3300||b< -2750||y> -1700||p< -7500||z> -4300)continue;
        W.insert(t.ang);count++;
    }
    printf("region %d %zu\n",count,W.size());assert(count==60 && W.size()==30);
    // Even grant inaccessible combinations and repetition, but reject glances.
    map<int,vector<int>> fronts{{-28809,{}}};
    for(int n=0;n<=4;n++){
        map<int,vector<int>> next;
        int exact=0,bin=0,sector=0,minerr=65536,closest=0;
        for(auto &[h,path]:fronts){
            int travel=s16(h+n*32768);
            int d=abs(int(s16(travel+7328)));
            if(d<minerr)minerr=d,closest=h;
            exact+=d==0;
            bin+=travel>=-7328 && travel<=-7314;
            sector+=travel>=-7666 && travel<=-7058;
            if(n<4)for(int w:W)if(!glances(w,h)){
                auto k=path;k.push_back(w);
                next[s16(2*w-h)]=k;
            }
        }
        printf("extra %d reachable_yaws %zu nearest %d err %d exact %d bin %d sector %d path",n,fronts.size(),closest,minerr,exact,bin,sector);
        for(int a:fronts.at(closest))printf(" %d",a);
        puts("");
        fronts.swap(next);
    }
    int low=-28809,high=-28809;
    auto all=[](int a){
        for(int w:{1186,1185,1183,890})if(!glances(ts[w].ang,a))return false;
        return true;
    };
    assert(all(low));
    while(all(low-1))low--;
    while(all(high+1))high++;
    printf("all four glancing %d..32767 or -32768..%d\n",int(s16(low)),high);
    for(int w:{1186,1185,1183,890})
        printf("wall %d normal %d diff %d\n",w,ts[w].ang,abs(int(s16(ts[w].ang+28809))));
}

void windows(){
    M m=start;
    long long tries=0,pairs=0;
    for(int t=3619;t<=3683;t++){
        int w=frame(m);
        assert(w>=0);
        if(t<3663)continue;
        printf("base %d %d",t,w);m.print();puts("");
        if(t==3673)assert(m.x==aim.x && m.y==aim.y && m.z==aim.z && m.s==aim.s);
        for(int a=-32768;a<32768;a++){
            M q=m;q.a=a;tries++;
            int path[24]={},n=0;
            for(int k=t+1;k<=3684;k++){
                Pair ob;
                int u=frame(q,ob);
                if(u>0)path[n++]=u;
                if(ob.pair){
                    pairs++;
                    printf("pair %d %d %d %d",t,a,k,u);q.print();
                    printf(" turns");for(int j=0;j<n;j++)printf(" %d",path[j]);
                    puts("");
                }
                if(u<0)break;
            }
        }
    }
    printf("window %lld pairs %lld\n",tries,pairs);
}
struct Stats {
    long long starts=0,pairs=0,air=0,match=0,sector=0,after=0;
    map<int,long long> first,when;
    int positive=0,good=0;
    double best=1e9, bestxz=1e9;
    M seed{},end{},near0{},near1{};
    void run(M m){
        M b=m;
        starts++;
        int turns=0;
        for(int j=1;j<=13;j++){
            Pair p;
            int w=frame(m,p);
            if(p.pair){
                pairs++;
                if(pairs<=3){printf("drop %d %d",j,w);b.print();m.print();puts("");}
            }
            if(w<0){air+=w==-1;break;}
            if(w>0 && turns++ == 0)first[w]++;
            if(j==2){
                double d=hypot(m.x-aim.x,m.z-aim.z);
                if(d<bestxz){bestxz=d;near0=b;near1=m;}
                if(d<=1)match++;
            }
            if(w==1189||w==1190){
                after++;
                positive+=m.s>0;
                int h=s16(m.a+(m.s<0?32768:0));
                sector+=-14592<=h&&h<=-13984;
                good+=m.s>0&&-14592<=h&&h<=-13984;
                if(-14592<=h&&h<=-13984)when[j]++;
                double d=abs(int(s16(h+14322)));
                if(d<best){best=d;seed=b;end=m;}
            }
        }
    }
    void report(){
        printf("start %lld air %lld pair %lld at2_within1 %lld exit1189or1190 %lld sector %lld\n",starts,air,pairs,match,after,sector);
        printf("positive %d positive in sector %d\n",positive,good);
        printf("nearest XZ %.6f",bestxz);near0.print();near1.print();puts("");
        if(after){printf("nearest yaw %.0f",best);seed.print();end.print();puts("");}
        printf("timing");for(auto [j,k]:when)printf(" %d:%lld",j,k);puts("");
        if(after)for(int j=1;j<=13;j++){int t=frame(seed);printf("nearest step %d %d",j,t);seed.print();puts("");if(t<0)break;}
        printf("first");for(auto [w,k]:first)printf(" %d:%lld",w,k);
        puts("");fflush(stdout);
    }
};
void positions(){
    // Grid over hypothetical outgoing starts at the 1191/1192 plane.
    // Some points cannot occur in the game.
    auto &t=ts[1191];
    Stats narrow,wide;
    for(int i=999*4;i<=1683*4;i++){
        float x=i*.25f,z=(50.f-t.o-t.x*x)/t.z;
        M b{x,-1900,z,-318.6427001953125f,-28809,0};
        b.f=floorAt(x,b.y,z,b.y);
        if(!b.f||b.y< -2450||b.y> -2100)continue;
        for(int a=-28815;a<=-28809;a++){
            b.a=a;narrow.run(b);
        }
        for(int a=-32768;a<32768;a+=16){
            int d=abs(int(s16(t.ang-a)));
            if(d<=21845)continue;
            b.a=a;wide.run(b);
        }
    }
    narrow.report();wide.report();
}

// The same first supplied yaw search as fast1001 but keep the ordinary
// facing after 1191. Search for steering from an early freefall or turn.
struct Row {string file; int t,id; M m;};
void all_starts(const char* path){
    ifstream in(path);assert(in);
    Row s;vector<Row> v;set<tuple<float,float,float>> seen;
    while(in>>s.file>>s.t>>s.id>>s.m.x>>s.m.y>>s.m.z>>s.m.s>>s.m.a>>s.m.f){
        for(int j=1;j<=15;j++){
            if(frame(s.m)||s.m.a)break;
            s.t++;
            if(s.m.z>3010||s.m.z<1650||s.m.s>-366)continue;
            if(seen.emplace(s.m.x,s.m.z,s.m.s).second)v.push_back(s);
        }
    }
    assert(in.eof()&&v.size()==83885);
    long long extra=0,count=0,merged=0,orders=0,pairs=0,turning=0,unsupported=0;
    map<int,long long> freefall,which;
    M early{},fast{};Row re{},rf{};int ae=0,af=0;
    double best=1e7;
    set<int> yaws;
    for(int a=-5679;a<=-5673;a++)yaws.insert(a);
    for(int a=-5824;a<=-5504;a+=8)yaws.insert(a);
    for(int a:yaws){
        seen.clear();
        for(auto &r:v){
            M m=r.m;m.a=a;
            if(frame(m)!=770)continue;
            count++;
            if(!seen.emplace(m.z,m.s,m.y).second)continue;
            merged++;
            int ws[]={779,770,1130,1139,1001,1198,1191},i=0;
            for(int n=1;n<=60;n++){
                int w=frame(m);
                if(!w)continue;
                if(w!=ws[i++])break;
                if(w!=1191)continue;
                orders++;
                // A diagnostic second facing supplied immediately after 1191.
                for(int guess=-4832;guess<=-4818;guess++){
                    M r2=m; r2.a=guess;
                    int walls[]={1191,1037,1190,1037},u=0;
                    for(int k=1;k<=16;k++){
                        int i=frame(r2);
                        if(!i&&k>1)continue;
                        if(i!=walls[u++])break;
                        if(u==4){extra++;break;}
                    }
                }
                bool turned=false;
                for(int k=1;k<=17;k++){
                    Pair obs;int wall=frame(m,obs);
                    pairs+=obs.pair;
                    if(wall>0&&!turned){turning++;which[wall]++;turned=true;}
                    if(wall==-1){
                        freefall[k]++;
                        double d=hypot(m.x-919,m.z+5600.42);
                        if(d<best){best=d;early=m;re=r;ae=a;}
                        if(fabs(m.s)>fabs(fast.s)){fast=m;rf=r;af=a;}
                    }
                    if(wall<0){unsupported+=wall< -1;break;}
                }
                break;
            }
        }
    }
    printf("repeat route %lld / %lld\n",extra,orders*15);
    printf("tried %zu through 770 %lld merged %lld through 1191 %lld extra_turn %lld pairs %lld unsupported %lld\n",yaws.size()*v.size(),count,merged,orders,turning,pairs,unsupported);
    printf("first turns");for(auto [w,k]:which)printf(" %d:%lld",w,k);puts("");
    printf("fall");for(auto [n,k]:freefall)printf(" %d:%lld",n,k);puts("");
    auto show=[](const char* name,Row r,int a,M m){
        printf("%s %s %d @%d supplied %d",name,r.file.c_str(),r.id,r.t,a);r.m.print();m.print();puts("");
    };
    show("nearest",re,ae,early);show("fastest",rf,af,fast);
}

// The exact target heading can be produced on 1037 after 1191. Check
// the order separately from the position at which this heading appears.
bool repeat_route(M m) {
    int walls[]={1191,1037,1190,1037},u=0;
    for(int k=1;k<=16;k++){
        int i=frame(m);
        if(!i&&k>1)continue;
        if(i!=walls[u++])return false;
        if(u==4)return m.a==-7328;
    }
    return false;
}
void alternatives(){
    M origin{1408.999267578125f,-2300.967041015625f,-6362.015625f,-319.6427001953125f,-4832,1501};
    double best=1e9; M nearest{};int tried=0,found=0;
    for(int ix=1350*2;ix<=1700*2;ix++)for(int iz=-6440*2;iz<=-5740*2;iz++){
        M b{ix*.5f,-1900,iz*.5f,origin.s,-4832,0};
        b.f=floorAt(b.x,b.y,b.z,b.y);
        if(!b.f||b.y< -2450||b.y> -2100)continue;
        tried++;
        if(!repeat_route(b))continue;
        found++;
        double d=hypot(b.x-origin.x,b.z-origin.z);
        if(d<best){best=d;nearest=b;}
    }
    printf("offset %d / %d closest %.6f",found,tried,best);nearest.print();puts("");
    assert(nearest.x==1641.5f && nearest.z==-6230);
    M base{1620.32958984375f,-2282.549560546875f,-6228.7421875f,-318.6427001953125f,-4832,1502};
    for(int field=0;field<3;field++){
        int count=0,delta=100000;
        for(int i=-32768;i<=32768;i++){
            M m=base;
            float& f=field==0?m.s:field==1?m.x:m.z;
            f+=i/1024.f;
            if(!repeat_route(m))continue;
            count++;
            if(abs(i)<abs(delta))delta=i;
        }
        printf("adjust %d matches %d",field,count);
        if(count)printf(" closest %.9f",delta/1024.);
        puts("");
    }
    for(int k=0;k<=8;k++){
        M m=base;
        m.x+=(23496*8+k)/8192.f;
        assert(repeat_route(m)==(k>=7));
    }
}
int main(int argc,char**argv){
    init();
    region();
    windows();
    fflush(stdout);
    positions();
    alternatives();
    if(argc==2)all_starts(argv[1]);
}
