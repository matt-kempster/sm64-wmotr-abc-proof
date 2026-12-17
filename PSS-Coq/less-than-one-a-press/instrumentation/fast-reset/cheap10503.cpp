#include "../late-1042/search/motion.h"
// Neutral first-person deceleration from the lip-walk exact 1189 arrival.
constexpr float actual=286.725433349609375f;
constexpr float supplied=312.692230224609375f;
int bits_of(float v){int i;memcpy(&i,&v,4);return i;}
float to_float(int i){float f;memcpy(&f,&i,4);return f;}
M start(float speed,int yaw=-10503){
    return {1889.306640625f,-2253.903564453125f,-5819.15185546875f,speed,yaw,1507};
}
struct Seen {
    int prev=0, pair=0, first=0, rawq=0;
    float dx=0,dz=0;
    void step(int q,float x,float y,float z,int f,float vx,float vz){prev=0;}
    void touch(int q,float r,int w,float x,float z,float y){
        if(!q || r!=50)return;
        if(w==903){ first=q; dx=x; dz=z; }
        if(prev==903 && (w==1034 || w==1038)){pair=w;rawq=q;}
        prev=w;
    }
};
struct Result{
    int n=0, k=0, w=0;
    float s=0,x=0,z=0;
    M m{};
};
struct Stats{
    long trials=0;
    int early[4]={};
    map<int,Result> first,pair;
};
void take(map<int,Result>& d, int key, float s, int k, int w, Seen seen, M m){
    auto &r=d[key];
    if(!r.n||s<r.s)r={r.n,k,w,s,seen.dx,seen.dz,m};
    ++r.n;
}
void run(Stats &st,float s,int yaw=-10503,bool trace=false,bool emit=false){
    M m=start(s,yaw); ++st.trials;
    bool seen903=false;
    for(int k=1;k<=64 && fabs(m.s)>=220;++k){
        Seen seen;
        int w=frame(m,seen);
        if(seen.first&&!seen903){
            seen903=true;
            take(st.first,0,s,k,w,seen,m);
        }
        if(seen.pair){
            take(st.pair,seen.pair,s,k,w,seen,m);
            if(w==-1)take(st.pair,-seen.pair,s,k,w,seen,m);
        }
        if(emit){
            printf("%.12g %d %d %d %d %d",s,yaw,k,w,seen.first,seen.pair);
            m.print();puts("");
        }
        if(trace && (w||seen.pair||k<8)){
            printf("k %d wall %d 903q %d pair %d",k,w,seen.first,seen.pair);
            m.print(); puts("");
        }
        if(w<0){++st.early[-w];return;}
    }
    ++st.early[0];
}
void show(const Stats &s){
    printf("trials %ld completed %d air %d unsupported %d flat-wall %d\n",s.trials,s.early[0],s.early[1],s.early[2],s.early[3]);
    for(auto &d:{s.first,s.pair}) for(auto &[i,r]:d){
        printf("key %d hits %d min %.12g step %d wall %d raw %.9g %.9g end",i,r.n,r.s,r.k,r.w,r.x,r.z);
        r.m.print();puts("");
    }
}
int main(int argc,char **argv){
    init();
    if(argc==4 && string(argv[1])=="--trace"){
        Stats st;
        run(st,stof(argv[2]),stoi(argv[3]),true);
        show(st);
        return 0;
    }
    if(argc==2 && string(argv[1])=="--sample"){
        Stats st;
        run(st,actual,-10503,false,true);
        run(st,supplied,-14033,false,true);
        run(st,supplied,-10503,false,true);
        for(int i=220;i<=512;i++)run(st,i,-10503,false,true);
        return 0;
    }
    if(argc==2 && string(argv[1])=="--finish"){
        Stats st;
        for(int h=-32768;h<=32767;++h){
            M m=start(supplied,h);
            bool direct=true;
            for(int k=1;k<=64 && fabs(m.s)>=220;++k){
                Seen seen;
                int w=frame(m,seen);
                if(seen.pair){
                    printf("yaw %d step %d direct %d pair %d q %d wall %d",h,k,direct,seen.pair,seen.rawq,w);
                    m.print();puts("");
                }
                if(w)direct=false;
                if(w<0)break;
            }
        }
        return 0;
    }
    if(argc==2 && string(argv[1])=="--second"){
        // Measure the second turn when its heading is the one produced by
        // the unmodified lip return through 1042 and 1190.
        using A=tuple<double,float,int,int,float,float,float>;
        A best{1e6,0,0,0,0,0,0}, fast=best;
        int count=0, above=0;
        #pragma omp parallel
        {
            A b{1e6,0,0,0,0,0,0}, f=b;
            int c=0,n=0;
            #pragma omp for schedule(dynamic,1024)
            for(int i=bits_of(220.f);i<=bits_of(512.f);i++){
                float s=to_float(i); M m=start(s);
                int turns=0;
                for(int k=1;k<=12 && fabs(m.s)>=220;k++){
                    int w=frame(m);
                    if(w<0)break;
                    if(!w||++turns<2)continue;
                    if(m.a==-13945 && (w==1190||w==1189)){
                        double d=hypot(m.x-1889.306640625,m.z+5819.15185546875);
                        A candidate{d,s,k,w,m.x,m.z,m.s};
                        b=min(b,candidate); c++;
                        if(m.s>=306){f=min(f,candidate); n++;}
                    }
                    break;
                }
            }
            #pragma omp critical
            {best=min(best,b);fast=min(fast,f);count+=c;above+=n;}
        }
        cout<<setprecision(12)<<"second turns "<<count<<" above "<<above<<"\n";
        for(auto [distance,s,k,w,x,z,v]:{best,fast}){
            cout<<distance<<" entry "<<s<<" step "<<k<<" wall "<<w<<" XZ "<<x<<" "<<z<<" speed "<<v<<endl;
        }
        return 0;
    }
    if(argc==2 && string(argv[1])=="--ratio"){
        // Check the 903 plane and x extent used in the unpushed approach bound.
        auto &t=ts[903];
        assert(!t.proj && !t.y && t.x<0 && t.z>0);
        for(auto &v:t.v)assert(v.x>=620 && v.x<=919);
        double z0=(-51.-double(t.x)*620-t.o)/t.z;
        double z1=(51.-double(t.x)*919-t.o)/t.z;
        printf("903 Z %.12g %.12g\n",z0,z1);
        assert(z0>-5762 && z1<-5484);
        int n=0;
        for(int h=-32768;h<=32767;h+=16){
            double x=-sn(h), z=cs(h);
            if(x<=0||z<0.04*x||z>0.36*x)continue;
            assert(h>=-15984 && h<=-12512);
            n++;
        }
        printf("ratio bins %d\n",n);
        return 0;
    }
    if(argc==4 && string(argv[1])=="--direct"){
        int lo=stoi(argv[2]),hi=stoi(argv[3]);
        #pragma omp parallel for schedule(dynamic,1)
        for(int h=lo;h<=hi;h+=16){
            int count=0,air=0,best=0;
            for(int i=bits_of(305.f);i<bits_of(supplied);i++){
                M m=start(to_float(i),h);
                for(int j=1;j<=4;j++){
                    Seen seen;
                    int w=frame(m,seen);
                    if(seen.pair){
                        count++;
                        if(w==-1)air++;
                        if(!best)best=i;
                        break;
                    }
                    if(w)break;
                }
            }
            #pragma omp critical
            {printf("%d %d %d %.12g\n",h,count,air,to_float(best));fflush(stdout);}
        }
        return 0;
    }
    if(argc==2 && string(argv[1])=="--angles"){
        Stats st;
        for(int i=-32768;i<=32767;i++)run(st,actual,i);
        show(st);
        return 0;
    }
    if(argc!=3)return 1;
    int lo=bits_of(stof(argv[1])),hi=bits_of(stof(argv[2]));
    assert(lo>=bits_of(220.f) && hi<=bits_of(512.f) && lo<=hi);
    Stats total;
    #pragma omp parallel
    {
        Stats local;
        #pragma omp for schedule(dynamic,512)
        for(int i=lo;i<=hi;i++)run(local,to_float(i));
        #pragma omp critical
        {
            total.trials+=local.trials;
            for(int i=0;i<4;i++)total.early[i]+=local.early[i];
            for(auto p:{&Stats::first,&Stats::pair})for(auto [key,r]:local.*p){
                auto &t=(total.*p)[key]; int n=t.n+r.n;
                if(!t.n||r.s<t.s)t=r;
                t.n=n;
            }
        }
    }
    show(total);
}
