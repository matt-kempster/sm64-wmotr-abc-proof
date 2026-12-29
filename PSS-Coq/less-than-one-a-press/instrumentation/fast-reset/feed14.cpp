// Controller-bank starts with projected final steps and ground suffixes.
// See feed14.md for the action and first-slide assumptions.
#include "return_bank.h"
#define PSS_PIN_RETURN
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "turn-drop1191.cpp"
#pragma GCC diagnostic pop
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
#include "first_slide.h"

namespace deck {
constexpr int ids[]={1548,1549,1550,1552,1553,1597,1599,1601,1602,1606,1612,1614,1615,1619};
int indexOf[2048];
struct Case {
    int row=0,step=0;
    M m{};
    bool better(const Case &j) const {
        return abs(m.s)>abs(j.m.s)||(abs(m.s)==abs(j.m.s)&&tie(row,step)<tie(j.row,j.step));
    }
    void add(const Case &j){if(j.better(*this))*this=j;}
};
struct Count {
    long long quarters=0,ends=0,positive=0,down=0,downPos=0,restart=0;
    Case fastest,eligible,air;
    void add(const Count& b){
        quarters+=b.quarters; ends+=b.ends;positive+=b.positive;
        down+=b.down;downPos+=b.downPos;restart+=b.restart;
        fastest.add(b.fastest);eligible.add(b.eligible);air.add(b.air);
    }
};
struct Totals {
    Count tally[15];
    long long checks=0,hit=0;
    struct Trace {
        Count* tally;
        void step(int q,float,float,float,int f,float,float){
            if(q>1&&indexOf[f])tally[indexOf[f]].quarters++;
        }
        void touch(int,float,int,float,float,float){}
    };
    void scan(int row,int t0,M m,int cut){
        Trace obs{tally};
        bool any=false;
        for(int t=t0+1;t<=4100&&abs(m.s)>=cut;t++){
            int w=frame(m,obs);
            if(w<0)break;
            ++checks;
            int k=indexOf[m.f];
            if(!k)continue;
            auto &c=tally[k];
            any=true;
            ++c.quarters;
            ++c.ends;
            c.fastest.add({row,t,m});
            bool downhill=abs(int(s16(ts[m.f].ang-m.a)))<16384;
            c.down+=downhill;c.positive+=m.s>0;
            if(!downhill||m.s<=0)continue;
            ++c.downPos;
            c.eligible.add({row,t,m});
            Entry p{};
            if(!startPoint(m.f,m.x,m.z,p)||p.input.y!=m.y)continue;
            Contacts touches{};
            Exit out{};
            if(roll(p,slide303(m,0,1.f),touches,out)){
                ++c.restart;c.air.add({row,t,m});
            }
        }
        hit+=any;
    }
    void add(const Totals& b){
        for(int k=1;k<=14;k++)tally[k].add(b.tally[k]);
        checks+=b.checks;hit+=b.hit;
    }
};
Totals combined{};
// Counterfactual control case. Keep the fastest archived location from
// each of the five visited floors, but supply the slide and turn freely.
void supplied(const Case &entry){
    M m=entry.m;
    if(!entry.step)return;
    Entry p{};
    p.input=m;
    p.x=m.x;p.z=m.z;
    wall(p.x,m.y+60,p.z,50,0);wall(p.x,m.y+30,p.z,24,0);
    float h;
    if(floorAt(p.x,m.y,p.z,h)!=m.f){printf("new floor before slide %d\n",m.f);return;}
    int checks=0,exits=0,actual=0,aligned=0;
    Motion fastest{},best{};
    Exit where{};
    int a=0,b=0;
    for(int yaw=-32768;yaw<32768;yaw+=16){
        // Choose one strictly downhill facing from this bin, if any.
        m.a=yaw;
        if(abs(int(s16(ts[m.f].ang-m.a)))>=16384){
            m.a+=15;
            if(abs(int(s16(ts[m.f].ang-m.a)))>=16384)continue;
        }
        for(int d=-32768;d<32768;d+=16){
            Motion vel=slide303(m,d,1.f);
            ++checks;
            if(vel.s>best.s)best=vel;
            Contacts c{};Exit out{};
            if(!roll(p,vel,c,out))continue;
            exits++;
            actual+=live(out.end.f);
            if(vel.s>fastest.s){a=m.a;b=d;fastest=vel;where=out;}
            aligned+=vel.s>=285.298f;
        }
    }
    printf("supplied %d tests %d best %.9g left %d live %d alignedSpeed %d",m.f,checks,best.s,exits,actual,aligned);
    if(exits){printf(" incoming %d relative %d q%d",a,b,where.q);where.end.print();}
    puts("");
}
template<class T>void run(const string &label,const vector<T> &rows,int cut,size_t expected){
    assert(rows.size()==expected);
    Totals all{};
    #pragma omp parallel
    {
        Totals a{};
        #pragma omp for schedule(dynamic,128)
        for(int i=0;i<(int)rows.size();i++)a.scan(i,rows[i].t,rows[i].m,cut);
        #pragma omp critical
        all.add(a);
    }
    combined.add(all);
    printf("%s rows %zu entered %lld completed %lld cut %d\n",label.c_str(),rows.size(),all.hit,all.checks,cut);
    for(int k=1;k<=14;k++){
        auto &c=all.tally[k];
        printf("%d q %lld ends %lld positive %lld downhill %lld both %lld suppliedForwardExit %lld\n",
            ids[k-1],c.quarters,c.ends,c.positive,c.down,c.downPos,c.restart);
        auto show=[&](const Case &x,const char* name){
            if(!x.step)return;
            const auto &p=rows[x.row];
            printf("  %s row %d ",name,x.row);
            if constexpr(is_same_v<T,Record>)printf("%s ",p.src.c_str());else printf("batch %d ",p.batch);
            printf("id %d t %d",p.id,x.step);x.m.print();puts("");
        };
        show(c.fastest,"fast");show(c.eligible,"downPos");show(c.air,"exit");
    }
    fflush(stdout);
}
}
int main(int argc,char **argv){
    init();indexCeilings();
    int k=0;
    for(int id:deck::ids){assert(ts[id].y>=.9848077f);deck::indexOf[id]=++k;}
    deck::run("return",readStarts(),1,402571);
    deck::run("walk",inputs(),1,1381711);
    if(argc>1&&string(argv[1])=="--all"){
        auto bank=[](string path,int offset,int n){deck::run(path,walks(path,offset),220,n);};
        bank("../west1509/bends",100000,1477490);
        bank("../west1509/seeds",10000,5092515);
        bank("../sweep1184/seeds",0,4679593);
        bank("../sweep1184/east-seeds",0,1668200);
        bank("../sweep1184/tune-seeds",0,955324);
    }
    for(int i=1;i<=14;i++)deck::supplied(deck::combined.tally[i].fastest);
}
