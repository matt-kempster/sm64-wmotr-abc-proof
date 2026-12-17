// Supply a different exit from one bend triangle. Time and signed speed
// follow the controller history. The offset line alone grants no prior hit.
#include "../late-1042/search/motion.h"
struct Obs {
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int i,float,float,float){
        if(prev==903&&q&&r==50&&(i==1034||i==1038))pair=i;
        prev=q&&r==50?i:0;
    }
};
struct Best{
    double score=1e9;
    long count=0;
    M start{},end{};int k=0,last=0;
    void use(double d,M b,M m,int t,int w,long n=1){
        count+=n;
        if(d<score){score=d;start=b;end=m;k=t;last=w;}
    }
};
struct Summary{
    long n=0;
    map<string,Best> v;
    void follow(M b,int k0,bool trace=false){
        ++n;
        M m=b;
        int prev=0,when=0;
        for(int k=k0+1;k<=3685;k++){
            Obs o;int w=frame(m,o);
            if(trace&&(w||o.pair||k==3674||k==3675)){
                printf("%d %d %d",k,w,o.pair);m.print();puts("");
            }
            if(o.pair){
                v["pair"].use(-m.s,b,m,k,w);
                if(w==-1&&m.s>0&&m.x>=919)v["air"].use(-m.s,b,m,k,w);
            }
            if(w<0)break;
            if(k==3672)v["outer"].use(hypot(m.x-2200,m.z+4812),b,m,k,w);
            if(k==3674&&m.s>0){
                double d=min({hypot(m.x-1620,m.z+5054),hypot(m.x-1490,m.z+5024),
                              hypot(m.x-1450,m.z+5015),hypot(m.x-1410,m.z+5006)});
                v["distance"].use(d,b,m,k,w);
                if(m.x>0&&m.z< -4000&&sn(m.a)<0&&cs(m.a)<0)
                    v["west"].use(d,b,m,k,w);
                if(abs(int(s16(m.a+20407)))<1024)v["aim"].use(d,b,m,k,w);
            }
            if(k==3675&&m.s<0)v["inner"].use(hypot(m.x-1353.2865,m.z+5177.039),b,m,k,w);
            if(!w)continue;
            if((w==1041||w==1045)&&m.s<0)v["1041"].use(k,b,m,k,w);
            if((w==1189||w==1190)&&m.s>0){
                if(k<=3678){
                    v["1189"].use(k,b,m,k,w);
                    if(sn(m.a)<0)v["left"].use(abs(int(s16(m.a+14033))),b,m,k,w);
                    if(prev==1041||prev==1045)v["via"].use(k-when,b,m,k,w);
                }
            }
            prev=w;when=k;
        }
    }
    void add(const Summary& s){
        n+=s.n;
        for(auto& [a,t]:s.v)v[a].use(t.score,t.start,t.end,t.k,t.last,t.count);
    }
    void report(int w){
        cout<<"wall "<<w<<" n "<<n<<"\n";
        for(auto &[a,t]:v){
            printf("%s %ld %.6f",a.c_str(),t.count,t.score);
            t.start.print();printf(" to %d %d",t.k,t.last);t.end.print();puts("");
        }
        fflush(stdout);
    }
};
constexpr float base=376.69781494140625f;
int main(int argc,char**argv){
    init();
    if(argc==1){
        for(int w:{1007,1014,1015,1019,1201,1200,1199,1026,1022,1027,1031,1184,1196,1194,1187,1188,1186,1041,1045,1189})
            printf("%d %d\n",w,ts[w].ang);
        M m{-5904.0283203125f,-4563.10302734375f,3817.973388671875f,-base,0,782};
        Summary r;r.follow(m,3614,true);return 0;
    }
    if(argc==6){
        M b{stof(argv[1]),-1900,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        b.f=floorAt(b.x,b.y,b.z,b.y);b.print();puts("");
        Summary r;r.follow(b,stoi(argv[5]),true);return 0;
    }
    int w=stoi(argv[1]),k=stoi(argv[2]),scale=stoi(argv[3]),stride=stoi(argv[4]);
    auto &t=ts[w];bool along=fabs(t.x)>fabs(t.z);
    int lo=9999,hi=-9999;
    for(auto &p:t.v){int j=along?p.z:p.x;lo=min(lo,j);hi=max(hi,j);}
    Summary s;
    #pragma omp parallel
    {
        Summary r;
        #pragma omp for schedule(dynamic,4)
        for(int i=lo*scale;i<=hi*scale;++i){
            float v=float(i)/scale;
            float x=along?(50-t.o-t.z*v)/t.x:v;
            float z=along?v:(50-t.o-t.x*v)/t.z;
            M b{x,-1900,z,(k<0?-1:1)*(base-(abs(k)-3614)),0,0};
            b.f=floorAt(x,b.y,z,b.y);
            if(!b.f||b.y< -3200||b.y> -2100)continue;
            for(int a=-32768;a<32768;a+=stride){
                int delta=abs(int(s16(t.ang-a)));
                if((b.s>0?delta:32768-delta)>=10922)continue;
                b.a=a;r.follow(b,abs(k));
            }
        }
        #pragma omp critical
        s.add(r);
    }
    s.report(w);
}
