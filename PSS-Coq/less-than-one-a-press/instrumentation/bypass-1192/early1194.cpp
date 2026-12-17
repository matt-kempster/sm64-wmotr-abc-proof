// Prepared heading tests at the early 1194 turn.
#include "../late-1042/search/motion.h"
struct Events {
   bool outer=false;
   int pair=0;
   double dist=1e9;
   float x=0,z=0;
   void step(int,float X,float,float Z,int,float vx,float vz){
       outer=false;
       if(vx<0&&vz>0){
          double d=hypot(X-918.995,Z+5598.142);
          if(d<dist){dist=d;x=X;z=Z;}
       }
   }
   void touch(int q,float r,int w,float,float,float){
       if(q&&r==50&&outer&&(w==1034||w==1038))pair=w;
       outer=q&&r==50&&w==903;
   }
};
M start{-1510.15087890625f,-3000.885986328125f,-4324.123046875f,-333.55712890625f,9468,0};
M fast{1889.0225830078125f,-2253.903564453125f,-5819.63330078125f,316.55712890625f,-6962,1507};
bool tryPair(M m,int ticks,bool show){
    for(int j=1;j<=ticks;j++){
        Events e;
        int w=frame(m,e);
        if(show){printf("state %d %d %d raw %.9g %.9g",j,w,e.pair,e.x,e.z);m.print();puts("");}
        if(e.pair){
            if(w==-1&&m.x>=919)return true;
        }
        if(w)break;
    }
    return false;
}

// A second supplied facing at a completed update before the third reflection.
void entering(M m,int a,int sample){
    static long trials=0,turns=0,pairs=0;
    if(sample<0){
        cout<<"entering "<<trials<<" "<<turns<<" "<<pairs<<endl;
        return;
    }
    if(m.s>0||m.s<=-324)return;
    for(int i=-9664;i<=-6064;i+=16){
        for(int b:{i,i+15}){
            M t=m;
            t.a=b;
            trials++;
            for(int j=1;j<=6;j++){
                int w=frame(t);
                if(!w)continue;
                if(w==1189){
                    turns++;
                    if(tryPair(t,6,false)){
                        pairs++;
                        cout<<"incoming "<<a<<" "<<sample<<" "<<b<<" "<<j<<endl;
                    }
                }
                break;
            }
        }
    }
}

void variants(){
    int first,x,y,b,k;
    M m;
    ifstream in("../early1194/starts");
    assert(in.good());
    double closest=1e9,close1194=1e9;
    int rows=0,reached=0,first1194=0,two=0,three=0,pairs=0;
    map<int,int> branches;
    map<int,int> angle3654;
    while(in>>first>>b>>x>>y>>k>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        rows++;
        int prev=0,last=0;
        for(;k<3720&&fabs(m.s)>=300;){
            k++;
            Events e;
            int w=frame(m,e);
            if(e.pair){
                pairs++;
                cout<<"controller pair "<<rows<<" "<<k<<" "<<e.pair<<endl;
            }
            if(w<0)break;
            if(k==3654){
                reached++;
                angle3654[m.a]++;
                double d=hypot(m.x-start.x,m.z-start.z);
                if(abs(m.a+6650)<=500&&d<closest){
                    closest=d;
                    printf("near3654 %.5f %d",d,rows);m.print();puts("");
                }
            }
            if(k==3655)branches[w]++;
            if(!w)continue;
            if(w==1194){
                first1194++;
                double d=hypot(m.x-384.8426818847656,m.z+6749.08837890625);
                if(d<close1194){
                    close1194=d;
                    printf("near1194 %.5f %d %d",d,rows,k);m.print();puts("");
                }
            }
            if(last==1194&&w==1038)two++;
            if(prev==1194&&last==1038&&w==1189){
                three++;
                printf("sequence row %d %d",rows,k);m.print();puts("");
            }
            prev=last;last=w;
        }
    }
    cout<<"controller "<<rows<<" "<<reached<<" "<<first1194<<" "<<two<<" "<<three<<" "<<pairs<<endl;
    for(auto [a,n]:angle3654)cout<<"yaw3654 "<<a<<" "<<n<<endl;
    for(auto [w,n]:branches)cout<<"wall3655 "<<w<<" "<<n<<endl;
}

void firstFacing(){
    array<int,3> count{};
    array<int,3> route{1194,1038,1189};
    int hits=0,total=0,lo=65536,hi=-65536;
    set<tuple<float,float,float,float>> seen;
    for(int a=-32768;a<=32767;a++){
        M m=start;
        m.a=a;
        int stage=0;
        for(int k=3655;k<=3678;k++){
            int w=frame(m);
            if(w){
                if(w!=route[stage])break;
                count[stage++]++;
            }
            if(stage==2)entering(m,a,k);
            if(stage!=3)continue;
            assert(m.a==-13820-a);
            lo=min(lo,a);hi=max(hi,a);
            seen.insert({m.x,m.y,m.z,m.s});
            // Aim near the corner right after 1189, or on the next three
            // completed updates until leaving the ground or turning again.
            for(int j=k;j<=k+3;j++){
                if(j!=k&&frame(m))break;
                if(m.s<307)break;
                int center=angle(-5598.5f-m.z,917.5f-m.x)&~15;
                for(int b=center-384;b<=center+384;b+=16){
                    M t=m;
                    t.a=b;
                    total++;
                    for(int h=1;h<=8&&t.s>=307;h++){
                        Events e;
                        int u=frame(t,e);
                        if(e.pair&&u==-1&&t.x>=919){
                            cout<<"second "<<a<<" "<<k<<" "<<j<<" "<<b<<" "<<h<<" "<<e.pair<<endl;
                            hits++;
                        }
                        if(u)break;
                    }
                }
            }
            break;
        }
    }
    entering(start,0,-1);
    cout<<"facings "<<count[0]<<" "<<count[1]<<" "<<count[2]<<" "<<lo<<" "<<hi<<" "
        <<seen.size()<<" "<<total<<" "<<hits<<endl;
}

int main(){
    init();
    start.f=floorAt(start.x,start.y,start.z,start.y);
    variants();
    firstFacing();
    M m=start;
    m.a=-6858;
    for(int k=3655;k<=3671;k++)frame(m);
    assert(m.x==fast.x&&m.y==fast.y&&m.z==fast.z&&m.s==fast.s&&m.a==fast.a);
    m.a=-14033;
    tryPair(m,8,true);
    int hits=0;
    for(int a=-32768;a<32768;a+=16){
        m=fast;
        m.a=a;
        if(tryPair(m,10,false))hits++;
    }
    cout<<"fixed speed "<<hits<<endl;
    int total=0;
    #pragma omp parallel for reduction(+:total)
    for(int a=-15104;a<=-12160;a+=16){
        int win=0,fst=-1,lst=-1;
        for(int i=310*128;i<=355*128;i++){
            M trial=fast;
            trial.a=a;trial.s=i/128.f;
            if(tryPair(trial,4,false)){
                win++;if(fst<0)fst=i;lst=i;
            }
        }
        if(win){
            printf("grid %d %d %.12g %.12g\n",a,win,fst/128.f,lst/128.f);
            total+=win;
        }
    }
    cout<<"grid total "<<total<<endl;
}
