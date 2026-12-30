// Trial continuations for surviving landing boxes. These start on the
// ground. They are separate from the interval arrival test in latealt.cpp.
#define PSS_LATEALT_LIBRARY
#include "latealt.cpp"

namespace trial {
using namespace alt;
struct Input {
    int band,f;
    float xl,xh,yl,yh,zl,zh;
};
struct Result {
    long input=0,launches=0,two=0,t30=0,t40=0,timeout=0,death=0;
    float minGap=INFINITY;
    int best=0,rel=0;
    M supplied{},exit{};
    int q=0;
    void test(M begin,Motion slide,const Entry& e,int d){
        input++;
        Contacts c;Exit r;
        if(!roll(e,slide,c,r)||r.end.s<280)return;
        launches++;
        Air a{r.end};
        int k=0;
        // Aligned-tail steering schedule. Keep only ordinary movement.
        for(int j=1;j<=40;j++){
            int state=a.test(j<=18?13344:11760);
            if(j==31&&state==3){
                timeout++;
                if(!live(a.m.f))death++;
                minGap=min(minGap,a.gap);
            }
            if(state!=1){
                if(j==40&&state==2&&a.m.f==1585)k=40;
                break;
            }
            if(j<40)k=j;
        }
        if(k>=2)two++;
        if(k>=30)t30++;
        if(k==40)t40++;
        if(!q||k>best||(k==best&&r.end.s>exit.s)){
            best=k;rel=d;supplied=begin;exit=r.end;q=r.q;
        }
    }
};
Result one(const Input& t) {
    Result result;
    int yaw[]={-23216,-23888,-22944};
    assert(t.band>=0&&t.band<3);
    // Integer queries plus a quarter unit away from zero stay in the
    // same truncation cells. Try every fourth integer on both axes.
    for(int x=int(t.xl);x<=int(t.xh);x+=4)
    for(int z=int(t.zl);z<=int(t.zh);z+=4){
        float px=x+(x<0?-.25f:.25f),pz=z+(z<0?-.25f:.25f);
        if(px<t.xl||px>t.xh||pz<t.zl||pz>t.zh)continue;
        Entry e{};
        if(!startPoint(t.f,px,pz,e)||!e.airClear||e.input.y<t.yl||e.input.y>t.yh)continue;
        e.input.a=yaw[t.band];e.input.s=291.265625f;
        for(int d:{-3376,0,8192,-8192,16384,-16384}){
            Motion m=slide303(e.input,d,1.f);
            result.test(e.input,m,e,d);
        }
    }
    return result;
}
void run(const string& table){
    ifstream in(table);assert(in);string line;assert(getline(in,line));
    vector<Input> rows;
    while(getline(in,line)){
        Input a;
        assert(sscanf(line.c_str(),"%d,%d,%f,%f,%f,%f,%f,%f",&a.band,&a.f,&a.xl,&a.xh,&a.yl,&a.yh,&a.zl,&a.zh)==8);
        rows.push_back(a);
    }
    vector<Result> done(rows.size());
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(int i=0;i<int(rows.size());i++)done[i]=one(rows[i]);
    puts("tile,band,floor,starts,launches,two,t30,t40,timeout31,death31,min_gap,best,supply_x,supply_y,supply_z,speed,yaw,relative,takeoff_q,x,y,z,out_speed,out_yaw,over");
    for(int i=0;i<int(rows.size());i++){
        auto r=done[i];
        printf("%d,%d,%d,%ld,%ld,%ld,%ld,%ld,",i+1,rows[i].band,rows[i].f,r.input,r.launches,r.two,r.t30,r.t40);
        printf("%ld,%ld,",r.timeout,r.death);
        if(r.timeout)printf("%.9g",r.minGap);
        putchar(',');
        if(r.q){
            auto m=r.supplied,n=r.exit;
            printf("%d,%.9g,%.9g,%.9g,%.9g,%d,%d,%d,%.9g,%.9g,%.9g,%.9g,%d,%d\n",
                   r.best,m.x,m.y,m.z,m.s,m.a,r.rel,r.q,n.x,n.y,n.z,n.s,n.a,n.f);
        }else puts(",,,,,,,,,,,,,");
    }
}
}
int main(int argc,char**argv){assert(argc==2);setup();indexCeilings();trial::run(argv[1]);}
