// Exact speed rear-X intervals and JP starts for the flat-lip join.
#include "../late-1042/search/motion.h"

constexpr int goal[]={1055,1014,1200,1190,1037,1189};
struct Obs {
    int touches=0,prev=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if(prev==903 && q && r==50 && (id==1034||id==1038))touches|=1<<6;
        prev=q&&r==50?id:0;
        if(id<1014||id>1200)return;
        for(int j=0;j<6;j++)if(id==goal[j])touches|=1<<j;
    }
};
struct Count{
    int rows=0,falls=0;
    int push[7]={},turn[6]={},right[6]={};
    float startx[6]={},best[6]={};
    void add(const Count &c){
        rows+=c.rows; falls+=c.falls;
        for(int j=0;j<7;j++){
            push[j]+=c.push[j];
            if(j>=6)continue;
            turn[j]+=c.turn[j];
            right[j]+=c.right[j];
            if(c.best[j]>best[j]){best[j]=c.best[j];startx[j]=c.startx[j];}
        }
    }
};
void follow(M m, Count &c, int key=-1){
    float start=m.x;
    Obs o;
    int turns=0, matched=0;
    ++c.rows;
    for(int j=1;j<=110&&fabsf(m.s)>=300;j++){
        o.prev=0;
        int w=frame(m,o);
        if(w<0){c.falls+=w==-1;break;}
        if(key>=0 && w)
            cout<<key<<" "<<j<<" "<<w<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<"\n";
        for(int k=0;k<6;k++)if(w==goal[k]){
            turns|=1<<k;
            if((m.s>0)==bool(k&1)){
                matched|=1<<k;
                if(fabsf(m.s)>c.best[k]){
                    c.startx[k]=start;
                    c.best[k]=fabsf(m.s);
                }
            }
        }
    }
    for(int j=0;j<7;j++){
        c.push[j]+=(o.touches>>j)&1;
        if(j>=6)continue;
        c.turn[j]+=(turns>>j)&1;
        c.right[j]+=(matched>>j)&1;
    }
}
void report(const Count &c){
    cerr<<setprecision(13)<<"rows "<<c.rows<<" falls "<<c.falls<<" pairs "<<c.push[6]<<"\n";
    for(int j=0;j<6;j++)
        cerr<<goal[j]<<" touched "<<c.push[j]<<" reflected "<<c.turn[j]<<" desired sign "
            <<c.right[j]<<" max "<<c.best[j]<<" startX "<<c.startx[j]<<"\n";
}
int main(int argc,char**argv){
    init();cout<<setprecision(11);
    Count t;
    if(argc==2){
        ifstream in(argv[1]);assert(in);
        int key;
        M m;
        while(in>>key>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)
            follow(m,t,key);
    }else{
        const int west[]={int(-6946.51416015625*2048),int(-5972.99951171875*2048)};
        const int east[]={int(-6741.00048828125*2048),int(-5767.48486328125*2048)};
        for(int i=0;i<2;i++){
            Count side;
            #pragma omp parallel
            {
                Count local;
                #pragma omp for schedule(dynamic,1024)
                for(int x=west[i];x<=east[i];x++)
                    follow({x/2048.f,-4587,6475,-383.783966064453125f,0,1795},local);
                #pragma omp critical
                side.add(local);
            }
            report(side);
            t.add(side);
        }
        assert(t.rows==841788);
    }
    report(t);
}
