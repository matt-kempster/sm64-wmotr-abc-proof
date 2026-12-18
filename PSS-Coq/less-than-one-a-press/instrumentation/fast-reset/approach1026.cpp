// Change the 1201 approach before crossing 1026. All starting facings
// here are supplied. Prior controller traces end on sample 3661.
#include "pair1198.h"
struct Probe:Pair {
    bool inner=false;
    void touch(int q,float r,int w,float x,float z,float y){
        Pair::touch(q,r,w,x,z,y);
        if(q && (w==1022 || w==1026))inner=true;
    }
};
struct Best {
    long count=0;
    double dist=1e12;
    string text;
    void add(const Best &b){
        count+=b.count;
        if(b.dist<dist){dist=b.dist;text=b.text;}
    }
};
using Report=map<string,Best>;
void scan(Report &report,M m){
    M start=m;
    int turns[24]={}, n=0;
    bool touch=false,near=false,far=false;
    double d=1e12;
    for(int j=1;j<=18;j++){
        Probe obs;
        int w=frame(m,obs);
        touch|=obs.inner;
        if(w>0){
            turns[n++]=w;
            if(w==1022 || w==1026)near=true;
            if(w==1184 || w==1196)far=true;
        }
        auto log=[&](const char* key,double cost){
            auto &b=report[key];
            b.count++;
            if(cost>=b.dist)return;
            b.dist=cost;
            ostringstream out;
            out<<setprecision(10)<<start.x<<" "<<start.y<<" "<<start.z<<" "<<start.s<<" "<<start.a
               <<" +"<<j<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" via";
            for(int i=0;i<n;i++)out<<" "<<turns[i];
            b.text=out.str();
        };
        d=hypot(m.x-921.32,m.z+5599.14);
        if(obs.pair)log("pair",d);
        if(w<0){
            if(w==-1){
                log("air",d);
                if(j<=11){
                    log("early",d);
                    if(near && !far)log("earlyNear",d);
                    if(touch && !near && !far)log("earlyBrush",d);
                }
                if(near && !far)log("airNear",d);
                if(near && far)log("airBoth",d);
            }else log("unsupported",d);
            return;
        }
        if((w==1022 || w==1026) && n==1)log("firstNear",abs(int(s16(m.a+2582))));
        if((w==1184 || w==1196) && n==2 && near)log("cross",-abs(m.s));
        if(w==1189 && near)log("1189",-abs(m.s));
        if(j==13 && near && far)log("target",hypot(m.x-1221.522,m.z+5667.026));
    }
}
void print(const Report &stats){
    for(auto &[k,b]:stats)cout<<k<<" "<<b.count<<" "<<b.dist<<" "<<b.text<<"\n";
}
int main(){
    init();
    Report actual;
    for(int a=-32768;a<=32767;a++){
        scan(actual,{-1464.4205322f,-2847.451416f,-5339.9033203f,329.5874634f,a,1476});
        scan(actual,{-1462.9185791f,-2846.32543945f,-5346.15527344f,329.7839661f,a,1476});
    }
    cout<<"supplied headings 131072\n";
    print(actual);
    auto &t=ts[1201];
    vector<Report> reports(588);
    long total=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:total)
    for(int i=0;i<=587;i++){
        float x=-1493-i*(141.f/587)+50*t.x,z=-5435+i+50*t.z;
        float y=0; int f=floorAt(x,-2550,z,y);assert(f && f<1781);
        for(int a=-32768;a<=32767;a+=16){
            if(abs(int(s16(t.ang-a)))>=0x2aaa || sn(a)*t.x+cs(a)*t.z<=0)continue;
            for(float speed:{325.f,329.5874634f,329.7839661f,335.f}){
                total++;
                scan(reports[i],{x,y,z,speed,a,f});
            }
        }
    }
    Report sum;
    for(auto &r:reports)for(auto &[k,b]:r)sum[k].add(b);
    cout<<"surface grid "<<total<<"\n";
    print(sum);
}
