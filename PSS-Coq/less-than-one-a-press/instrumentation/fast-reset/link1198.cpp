// Earlier changes on the controller side route. Only the late yaw can be
// changed after 997. Compare with the JP controls in link1198.py.
#include "pair1198.h"

constexpr M before997{-1886.32763671875f,-3072.326904296875f,-3303.104248046875f,315.3768615722656f,12931,1456};
constexpr M after1139{-5454.40185546875f,-3587.864990234375f,-4530.60205078125f,327.3768615722656f,12931,1423};
struct Counts {
    int tried=0, first=0, second=0, third=0, exits=0, pairs=0, launch=0;
    float low=1e6;
    double nearest=1e6,delta=1e6;
    M seed{},exit{};
    void report(const char* name) {
        printf("%s tried %d 997 %d 1198 %d 1191 %d exits %d pairs %d launches %d\n",
               name,tried,first,second,third,exits,pairs,launch);
        if(delta<1e6){
            printf("closest %.9f",delta);seed.print();exit.print();puts("");
        }
        fflush(stdout);
    }
};

void screen(Counts &c,M b,int initialLimit,int late=-7408) {
    ++c.tried;
    M m=b;
    int order[3]={997,1198,1191},n[3]={},turns=0;
    M post[3]={};
    for(int i=1;i<=initialLimit+26;++i){
        int w=frame(m);
        if(!w){
            if(!turns && i==initialLimit)return;
            continue;
        }
        if(w!=order[turns])return;
        n[turns]=i;
        post[turns++]=m;
        if(turns==1)++c.first;
        if(turns==2)++c.second;
        if(turns==3)break;
    }
    if(turns!=3)return;
    ++c.third;
    for(int d=0;d<=4;++d) {
        if(d && frame(m)!=0)return;
        M p=m;
        p.a=late;
        if(frame(p)!=1189)continue;
        ++c.exits;
        M out=p;
        if(abs(p.s-314.78070068)<.0001){
            double e=hypot(p.x-1899.430419921875,p.z+5802.0029296875);
            if(e<c.delta){c.seed=b;c.exit=p;c.delta=e;}
        }
        for(int j=1;j<=6;++j) {
            Pair obs;
            int w=frame(p,obs);
            if(obs.pair) {
                ++c.pairs;
                if(w==-1 && p.s>0 && p.x>=919){
                    ++c.launch;
                    double dist=hypot(b.x-before997.x,b.z-before997.z);
                    if(b.s<c.low || dist<c.nearest || c.launch<4) {
                        printf("drop");b.print();
                        for(int k=0;k<3;k++){printf(" %d@%d",order[k],n[k]);post[k].print();}
                        printf(" coast %d",d);m.print();
                        printf(" h %d exit",late);out.print();printf(" pair %d",j);p.print();puts("");
                    }
                    c.low=min(c.low,b.s);c.nearest=min(c.nearest,dist);
                }
                break;
            }
            if(w<0) break;
        }
    }
}

void anchored(M base,int limit,int low,int high){
    Counts a,b;
    for(int i=low*128;i<=high*128;++i) {
        M p=base;
        p.s=i/128.f;
        screen(a,p,limit);
        // Sample four headings per 16-unit lookup bin.
        for(int h=12000;h<14000;h+=4) {
            p.a=h;
            screen(b,p,limit);
        }
    }
    a.report("speed");b.report("angle");
}

void shift(){
    Counts c;
    for(int r=0;r<=120;++r)
    for(int x=-r;x<=r;++x)
    for(int z=-r;z<=r;++z){
        if(max(abs(x),abs(z))!=r)continue;
        M b=before997;
        b.x+=x; b.z+=z;
        b.f=floorAt(b.x,-2800,b.z,b.y);
        if(b.f<1400 || b.f>=1500)continue;
        for(int i=19;i<=24;++i) {
            b.s=314.78070068359375f+i;
            screen(c,b,1);
        }
    }
    c.report("shift");
}

// Vary X, facing and speed together at the measured Z before 997.
void offsets(){
    Counts c;
    for(int d=-180;d<=180;d++) {
        M b=before997;
        b.x+=d;
        b.f=floorAt(b.x,-2800,b.z,b.y);
        if(b.f<1400 || b.f>=1500)continue;
        for(int i=19;i<=24;++i) {
            b.s=314.78070068359375f+i;
            for(int h=12208;h<=13616;h+=4){
                b.a=h;
                screen(c,b,1);
            }
        }
    }
    c.report("offsets");
}

// Keep 12931 or adjust it slightly at each measured ordinary road point.
// Only speed and (in the second pass) yaw change. No position edits.
void phase(){
    M p=after1139;
    for(int k=0;k<=12;++k) {
        Counts same, aim;
        for(int i=19;i<=25;++i){
            M b=p;
            b.s=314.78070068359375f+i+12-k;
            for(int j=-1800;j<=1800;++j) {
                b.a=12931+j;
                screen(aim,b,16-k);
            }
        }
        for(int i=0;i<=40*512;++i){
            M b=p;
            b.s=310.f+12-k+i/512.f;
            screen(same,b,16-k);
        }
        printf("at %d ",3657+k);same.report("speed-only");
        printf("at %d ",3657+k);aim.report("yaw");
        frame(p);
    }
}
void fixed_yaw(){
    Counts count;
    for(int x=-400;x<=400;++x) for(int z=-400;z<=400;++z) {
        M p=before997;
        p.x+=x/8.f;
        p.z+=z/8.f;
        p.f=floorAt(p.x,-2800,p.z,p.y);
        if(p.f!=1456) continue;
        p.s=336.78070068359375f;
        screen(count,p,1);
    }
    count.report("fixed-yaw");
}

// Replay controller-origin table rows to a position before 997.
// For each positive-speed approach, change speed alone at that point.
// Track each row separately because the Wafel histories can differ.
void timed(Counts &c,const string &file,int line,M m){
    for(int t=0;t<52;++t){
        if(m.s>300 && m.a>=12300 && m.a<=13500 &&
           m.z< -3000 && m.x>=-3940 && m.x<=-1385){
            int dt=lround((-1650.-m.x)/310.);
            for(int n=max(19,dt+19);n<=dt+24;++n)
            for(float target:{314.625f,314.75f,314.78070068359375f,314.875f}) {
                M p=m;
                p.s=n+target;
                auto prev=c.launch;
                screen(c,p,9);
                if(c.launch>prev) {
                    printf("source %s %d +%d add %.8f original",file.c_str(),line,t,p.s-m.s);
                    m.print();puts("");fflush(stdout);
                }
            }
        }
        if(frame(m)<0)break;
    }
}
void tables(int argc,char **argv) {
    Counts c;
    for(int i=1;i<argc;i++){
        string file=argv[i];
        ifstream in(file);assert(in);
        string row;
        int line=0;
        bool reset=file.find("fast1205")!=string::npos||file.find("fast-join")!=string::npos||file.find("bend-inputs")!=string::npos;
        while(getline(in,row)){
            ++line;
            istringstream s(row);
            M m{};
            string name;
            int id,a,b,cam,d,e,n;
            if(file.find("side1198")==string::npos){
                s>>id;
                if(!reset){
                    if(file.find("lip-walk")!=string::npos)s>>a>>b>>cam>>d>>n;
                    else s>>name>>a>>b>>cam>>d>>e>>n;
                }
            }
            s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            assert(s);
            timed(c,file,line,m);
        }
    }
    c.report("table speed");
}

int main(int argc,char**argv){
    init();
    if(argc>1){tables(argc,argv);return 0;}
    phase();
    fixed_yaw();
    offsets();
    shift();
    anchored(before997,1,309,349);
    anchored(after1139,16,324,360);
}
