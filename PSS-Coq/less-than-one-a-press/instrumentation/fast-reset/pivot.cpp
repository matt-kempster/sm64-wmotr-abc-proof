// One turn supplied in place of the current facing, at any one of
// the fast route's measured deceleration positions. No angle change
// is assumed to be accessible during the lock.
#include "../late-1042/search/motion.h"
struct Obs {
    int prev=0,pair=0;
    bool rail=false;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        rail |= id==1014;
        if(prev==903&&q&&r==50&&(id==1034||id==1038))pair=id;
        prev=q&&r==50?id:0;
    }
};
struct Count {
    int trials=0,neg41=0,neg45=0,shorter=0,pos=0,good=0;
    float best=0;
    void add(const Count& b){
        trials+=b.trials;neg41+=b.neg41;neg45+=b.neg45;
        shorter+=b.shorter;pos+=b.pos;good+=b.good;best=max(best,b.best);
    }
};
void follow(M m,Count& c,int sample=0){
    ++c.trials;
    int inner=0,angle=m.a,first=0,out=0;
    for(int j=1;fabsf(m.s)>=306&&j<105;j++){
        Obs o;
        int w=frame(m,o);
        if(o.rail)break;
        if(o.pair&&w==-1&&m.x>=919&&m.s>0){
            ++c.good;
            if(sample){
                #pragma omp critical
                {
                    printf("candidate %d %d %d inner %d exit %d pair %d",sample,angle,j,first,out,o.pair);
                    m.print();puts("");
                }
            }
        }
        if(w<0)break;
        if(!w)continue;
        if((w==1189||w==1190)&&m.s>0){
            ++c.pos;c.best=max(c.best,m.s);
            if(inner&&j-inner<=3)++c.shorter;
            out=w;
        }
        inner=0;
        if((w==1041||w==1045)&&m.s<0){
            inner=j;first=w;
            if(w==1041)++c.neg41;
            else ++c.neg45;
        }
    }
}
void report(int k,const Count& c){
    printf("%d trials %d neg41 %d neg45 %d short %d pos %d best %.9g good %d\n",
           k,c.trials,c.neg41,c.neg45,c.shorter,c.pos,c.best,c.good);
}
int main(int argc,char** argv){
    init();
    if(argc==2&&string(argv[1])=="reset"){
        const int west[]={int(-6946.51416015625*2048),int(-5972.99951171875*2048)};
        const int east[]={int(-6741.00048828125*2048),int(-5767.48486328125*2048)};
        for(int i=0;i<2;i++){
            Count c;
            #pragma omp parallel
            {
                Count local;
                #pragma omp for schedule(dynamic,1024)
                for(int x=west[i];x<=east[i];x++)
                    follow({x/2048.f,-4587,6475,-383.783966064453125f,0,1795},local);
                #pragma omp critical
                c.add(local);
            }
            report(i,c);
        }
        return 0;
    }
    M m{-5900.7216796875f,-4563.10302734375f,3817.371826171875f,-376.783966064453125f,0,782};
    if(argc==2){
        assert(string(argv[1])=="146");
        m={-5782.5517578125f,-4587,6475,-383.7767333984375f,0,1795};
        for(int k=3608;k<=3614;k++)if(frame(m)<0)return 1;
        m.print();puts("");
    }
    vector<M> path;
    for(int k=3614;k<=3684;k++){
        path.push_back(m);
        Obs o;int w=frame(m,o);
        if(w||k==3651||k==3661||k==3674){printf("at %d %d",k+1,w);m.print();puts("");}
        if(w<0||o.rail)break;
    }
    vector<Count> counts(path.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(path.size());i++){
        M b=path[i];
        for(int a=-32768;a<=32767;a++){
            b.a=a;follow(b,counts[i],3614+i);
        }
    }
    Count total;
    for(int i=0;i<int(path.size());i++){
        report(3614+i,counts[i]);
        total.add(counts[i]);
    }
    report(0,total);
}
