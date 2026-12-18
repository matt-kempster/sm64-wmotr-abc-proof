// Supply a 997 exit. All subsequent steps are ordinary modeled turns.
#include "../late-1042/search/motion.h"

struct Touch {
    bool prev=false,pair=false,rail=false,hit=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int w,float,float,float){
        if(q && r==50){
            if(prev && (w==1034 || w==1038))pair=true;
            rail|=w==903 || w==1034 || w==1038;
            hit|=w==1189 || w==1190;
        }
        prev=q && r==50 && w==903;
    }
};
struct Screen {
    int tried=0,first=0,second=0,exact=0,early=0,pairs=0,rail=0,glance=0,air=0;
    double minimum=1e9;
    int amin=32768,amax=-32769;
    map<int,int> next;
    float west=1e9;
    M start{},turn{};
    void record(M origin,M m){
        ++second;
        minimum=min(minimum,m.x-0.24*(m.z+5900.));
        if(m.x<west) {west=m.x;start=origin;turn=m;}
        int physical=s16(m.a+(m.s<0?32768:0));
        amin=min(amin,physical); amax=max(amax,physical);
        bool touch=false,side=false;
        for(int i=1;i<=24;++i) {
            Touch c;
            int w=frame(m,c);
            touch|=c.rail;
            side|=c.hit;
            if(c.pair){++pairs;break;}
            if(w<0){if(w==-1)++air;break;}
            if(w) {++next[w]; if(i<=12)++early;break;}
        }
        rail+=touch;glance+=side;
    }
    void search(M b){
        ++tried;
        M m=b;
        for(int i=1;i<=36;++i){
            int w=frame(m);
            if(!w)continue;
            if(w!=1198 && w!=1197)return;
            ++first;
            for(int j=1;j<=18;++j){
                int k=frame(m);
                if(!k)continue;
                if(k==1191 || k==1192){
                    if(w==1198 && k==1191)++exact;
                    record(b,m);
                }
                return;
            }
            return;
        }
    }
    void show(){
        printf("tested %d first %d second %d motion %d..%d next12 %d next24",tried,first,second,amin,amax,early);
        for(auto [w,c]:next)printf(" %d:%d",w,c);
        printf(" rail %d pairs %d touched1189/90 %d air %d\n",rail,pairs,glance,air);
        printf("exact %d min X at -5900 for slope 0.24 %.6f\n",exact,minimum);
        printf("westernmost");start.print();turn.print();puts("");fflush(stdout);
    }
};
// Of all one-extra-wall orders allowed at correction budget 200,
// only an extra 975, 976, 1189 or 1190 before 1191 remains.
void extra(){
    int tried=0, first=0, second=0, third=0;
    map<int,int> next;
    for(int x=-1894;x<=-1385;x+=3){
        auto &w=ts[997];
        M b{float(x),0,(50.f-x*w.x-w.o)/w.z,0,0,0};
        b.f=floorAt(b.x,-2700,b.z,b.y);
        if(b.f<1400 || b.f>=1500)continue;
        for(int v=300;v<=400;v+=5)for(int a=30464;a<=31216;a+=16){
            b.s=v;b.a=a;
            ++tried;
            M m=b;
            int stage=0, last=0;
            for(int t=1;t<=36;++t){
                int wall=frame(m);
                if(wall<0)break;
                if(!wall)continue;
                if(stage==0 && wall==1198) {++first;++stage;continue;}
                if(stage==1){
                    ++next[wall];
                    if(wall==975 || wall==976 || wall==1189 || wall==1190) {
                        ++second;++stage;last=wall;continue;
                    }
                }
                if(stage==2 && (wall==1191 || wall==1192)){
                    ++third;
                    if(third==1){printf("via %d",last);b.print();m.print();puts("");}
                }
                break;
            }
        }
    }
    printf("extra starts %d first %d second %d third %d next",tried,first,second,third);
    for(auto [id,n]:next)printf(" %d:%d",id,n);
    puts("");
}

int main(){
    init();
    extra();
    assert(ts[1197].ang==ts[1198].ang);
    assert(ts[1191].ang==ts[1192].ang);
    for(int sign:{-1,1}){
        Screen s;
        for(int x=-1894;x<=-1385;x+=4){
            auto &w=ts[997];
            M b{float(x),0,(50.f-x*w.x-w.o)/w.z,0,0,0};
            b.f=floorAt(b.x,-2700,b.z,b.y);
            if(b.f<1400 || b.f>=1500)continue;
            for(int v=280;v<=400;v+=4)for(int a=28883;a<=31131;a+=16){
                b.s=sign*v;
                b.a=s16(a+(sign<0?32768:0));
                // Mirror the same incidence guard back through 997.
                int before=s16(2*ts[997].ang-b.a);
                int d=abs(int(s16(ts[997].ang-before)));
                if(d>=0x2aaa && d<=0x5555)continue;
                s.search(b);
            }
        }
        printf("exit sign %d ",sign);
        s.show();
    }
}
