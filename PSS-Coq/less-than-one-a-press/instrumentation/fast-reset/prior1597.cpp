// Back up through the incoming airborne slide to the first (spent) bounce.
// Includes the whole final quarter height tolerance and all four phases.
#define PIN_FEED_INVERSE_LIBRARY
#include "pin_feed_inverse.cpp"
struct Seed1597{float x,y,z,s;int a;};
bool above(Step& p){
    if((p.x.w()+2)*(p.z.w()+2)>10000)return true;
    // For an intermediate airborne quarter the selected floor must
    // be BELOW the actual Y. Retain the whole bin of each surviving Y.
    float low=1e5,high=-1e5;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        float a=0,b=0;
        int lo=floorAt(x,p.y.l,z,a),hi=floorAt(x,p.y.h,z,b);
        if(lo==hi){
            if(lo&&a<p.y.h){low=min(low,max(a,p.y.l));high=p.y.h;}
        }else for(int y=int(p.y.l);y<=int(p.y.h);y++){
            float h;
            if(floorAt(x,y,z,h)&&h<y+1.f){low=min(low,max(h,y-1.f));high=max(high,y+1.f);}
        }
    }
    p.y={max(p.y.l,low),min(p.y.h,high)};
    return p.y.l<=p.y.h;
}
struct Bank1597 {
    Seed1597 t;
    vector<I> dx=vector<I>(67,I(0)),dz=dx;
    Bank1597(Seed1597 p):t(p){
        Goal goal{{t.x,t.y,t.z},t.s,0,t.a,t.a,true};
        for(int k=0;k<=66;k++){
            // Separate tables of allowed quarter motion before the last yaw.
            dx[k]=travel(true,goal,k,k*512);
            dz[k]=travel(false,goal,k,k*512);
        }
    }
    set<int> check(int i,int n,int q)const{
        float b=min(37.5f,2.f*i);
        Step p{t.x,{t.y-79.02f,t.y+.01f},t.z};
        for(int k=0;k<=4*n+q;k++){
            if(n==66&&k>=4*37+q){
                fprintf(stderr,"long suffix still open\n");abort();
            }
            if(k>=q&&(k-q)%4==0){
                int prev=(k-q)/4;
                if(n-prev+i>=30){
                    Step s=p;s.y=s.y+I(-501,81);
                    if(supports(s,false).empty())return {};
                }
                if(!undo(p,30,24)||!undo(p,60,50))return {};
            }
            if(k==4*n+q)break;
            if(k&&!above(p))return {};
            if(!undo(p,30,50)||!undo(p,150,50))return {};
            int prev=k<q?0:1+(k-q)/4;
            p.x=p.x-dx[prev];p.z=p.z-dz[prev];
            p.y=p.y-max(-75.f,b-4*(n-prev))*.25f+I(-.002f,.002f);
        }
        p.y=p.y+I(-1,1);
        return supports(p,true);
    }
};
int main(int argc,char**argv){
    assert(argc==2);setup();ifstream in(argv[1]);assert(in);
    string line;vector<Seed1597> data;
    while(getline(in,line)){
        istringstream row(line);string key;int mode,dir,f;
        Seed1597 t;
        row>>key;if(key!="unforced")continue;
        row>>mode>>dir>>t.x>>t.y>>t.z>>t.s>>t.a>>f;
        assert(row&&f==1597&&ts[1597].floor(t.x,t.z)==t.y);
        data.push_back(t);
    }
    assert(!data.empty());
    for(auto t:data){
        Bank1597 bank(t);int total=0,open=0;map<int,int> at;
        #pragma omp parallel for num_threads(3) schedule(dynamic) reduction(+:total,open)
        for(int i=1;i<=19;i++){
            for(int n=0;n<=66;n++){
                // A non-descending contact is possible on rising terrain.
                for(int q=1;q<=4;q++){
                    int weight=n==66?100:1;
                    auto s=bank.check(i,n,q);
                    total+=weight;
                    if(!s.empty()){
                        open+=weight;
                        #pragma omp critical
                        {for(int f:s)at[f]+=weight;}
                    }
                }
            }
        }
        printf("1597 x%.8g v%.3f yaw%d possible %d of %d",t.x,t.s,t.a,open,total);
        for(auto [f,num]:at)printf(" %d:%d",f,num);
        puts("");fflush(stdout);
    }
}
