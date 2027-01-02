// Whole-flight backward cuboids for the surviving 1033 freefall timings.
// Static geometry and table-driven motion only. See docs/t11-sweep.md.
#define T11_SOURCES_LIBRARY
#include "t11_sources.cpp"

namespace allfall {
using namespace fall1033;
using sources::Clock;

constexpr float cutP=10550.f;
constexpr float capP=10815.f;
double minimum(const V& v){
    double m=1e9;
    for(auto p:v)m=min(m,axis(p));
    return m;
}

// This certificate is needed only by the finer, supported-launch pass.
// Every listed wall, including a later hit in the same probe, is covered.
void projection(){
    for(float rad:{50.f,24.f})Barrier{rad,cutP}.check();
    double floorP=-1e9;
    for(auto &t:tiles)if(t.b.y.meets({-2500.f,-900.f}))
        floorP=max(floorP,2.*t.b.x.h-t.b.z.l);
    // Outward allowance for coordinate rounding on the ground quarter.
    double step=(269.+25.*2.86+1.)/.98*.25+.051;
    assert(floorP<cutP&&cutP+3.*step<capP);
    double gain=1e9;
    for(int r=0;r<25;r++){
        auto d=motion(r);
        gain=min(gain,double(d.z.l)-2.*d.x.h);
    }
    // Any earlier uncorrected quarter adds >130 to P in reverse.
    // Three such quarters starting above cutP exceed even capP.
    assert(gain>130&&cutP+3*130>capP);
    printf("supported screen: initial P <= %.0f, support tile P <= %.6f, reverse gain >= %.6f\n",
            capP,floorP,gain);
}
void project(V &v,int elapsed){
    if(elapsed<3&&elapsed!=0)return;
    float limit=elapsed?cutP:capP;
    V out;
    for(auto p:v){
        if(axis(p)>limit)continue;
        // Do not cut the boundary by rounding in either direction.
        p.x.h=min(p.x.h,(limit+p.z.h)*.5f+.01f);
        p.z.l=max(p.z.l,2.f*p.x.l-limit-.01f);
        insert(out,p);
    }
    v.swap(out);
}

struct State{
    V six,mid,coarse,refined;
    double nine=1e9;
    int parts=0;
};
V walk(Clock c,I depth,State* data){
    Step p=goal.goal;p.y=p.y-depth;
    V v={p};
    const bool fine=!data;
    for(int r=0;r<c.n;r++){
        // The full suffix screen keeps one-unit leaves. Earlier quarters
        // and independent depth slices allow four-unit leaves. No unresolved
        // leaf is discarded because of this speed/precision trade-off.
        float tol=(r<6&&!fine)?1.f:4.f;
        auto dir=motion(r);
        I dy=-min(18.75f,float(c.n-1-r));
        int k=r?4:c.q;
        for(int i=0;i<k;i++){
            int quarter=4*(c.n-1-r)+k-i;
            if(data&&quarter==11)data->mid=v;
            v=airprobe::freefall(v,dir,dy,goal.a0,goal.a1,r>0,r||i,tol);
            V tmp;
            for(auto u:v){
                u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
                crop(u);if(!valid(u))continue;
                if(i+1<k&&!freeAir(u))continue;
                insert(tmp,u);
            }
            v=tmp;
            if(i+1==k){
                v=airprobe::invert(airprobe::invert(v,30,24,false,0,0,false,tol),
                                   60,50,false,0,0,false,tol);
                if(r+1<c.n){
                    tmp.clear();for(auto u:v)if(freeAir(u))insert(tmp,u);
                    v=tmp;
                }
            }
            if(fine)project(v,quarter-1);
            if(v.empty())return {};
            if(v.size()>24)v={hull(v)};
        }
        if(data&&r==5)data->six=v;
        if(data&&r==8)data->nine=minimum(v);
    }
    return v;
}
State run(Clock c){
    State s;
    auto h=c.height();
    assert(-2500<h.l&&h.h< -900);
    I depth=depths[c.d];
    s.coarse=walk(c,depth,&s);
    // All source data before this point ignore the ground allowance.
    // For launches still possible below capP, repeat the entire reverse
    // calculation in narrow depth slices. Both passes must accept the
    // same three-dimensional departure, even when their subdivisions differ.
    if(minimum(s.coarse)<=capP)
        for(float d=depth.l;d<depth.h;d+=2){
            ++s.parts;
            for(auto z:walk(c,{d,min(depth.h,d+2)},nullptr))
                for(auto b:s.coarse)insert(s.refined,cut(z,b));
        }
    return s;
}
struct Table{
    ofstream out;
    Table(string file):out(file){
        assert(out);
        out<<"n,q,depth,box,xlo,xhi,ylo,yhi,zlo,zhi\n"<<setprecision(9);
    }
    void write(Clock c,const V& v){
        int j=0;
        for(auto p:v)sources::writeBox(out,c,j++,p);
    }
    void finish(){out.close();assert(out);}
};
void go(string filename,string dest){
    setup();alt::indexBlocks();launch1585::build();
    for(int a=goal.a0;a<=goal.a1;a++){
        assert(sn(a)==sn(goal.a0)&&cs(a)==cs(goal.a0));
        assert(sn(a+16384)==cs(a)&&cs(a+16384)==-sn(a));
    }
    auto cases=sources::clocks(filename);
    projection();
    vector<State> data(cases.size());
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for(int i=0;i<int(cases.size());i++)data[i]=run(cases[i]);
    Table six(dest+"/t11-six.csv"),mid(dest+"/t11-mid.csv"),
          coarse(dest+"/t11-coarse.csv"),fine(dest+"/t11-departures.csv");
    ofstream out(dest+"/t11-sweep.csv");assert(out);
    out<<"n,q,depth,six,mid,coarse,depth_parts,departures,min_P6,min_P9,min_Pstart\n";
    int cn=0,possible=0,parts=0,open=0;
    for(int i=0;i<int(cases.size());i++){
        auto c=cases[i];auto &s=data[i];
        six.write(c,s.six);mid.write(c,s.mid);coarse.write(c,s.coarse);fine.write(c,s.refined);
        cn+=!s.six.empty();possible+=!s.coarse.empty();parts+=s.parts;open+=!s.refined.empty();
        out<<c.tag()<<","<<s.six.size()<<","<<s.mid.size()<<","<<s.coarse.size()
           <<","<<s.parts<<","<<s.refined.size()<<setprecision(16);
        for(double x:{minimum(s.six),s.nine,minimum(s.coarse)}){
            out<<",";if(x<1e9)out<<x;
        }
        out<<"\n";
    }
    six.finish();mid.finish();coarse.finish();fine.finish();
    out.close();assert(out);
    printf("8..25 exact duration classes %zu, nonempty after six %d, complete backward %d\n",
           cases.size(),cn,possible);
    printf("additional depth slices %d, unresolved before actual ground join %d\n",parts,open);
}
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    allfall::go(argv[1],argv[2]);
}
