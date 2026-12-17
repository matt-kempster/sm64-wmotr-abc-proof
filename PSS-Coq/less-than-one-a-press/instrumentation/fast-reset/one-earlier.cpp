// Follow the normal immediately before each of the two approaches.
#include "../late-1042/search/motion.h"
struct Query {
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int id,float,float,float){
        if(prev==903 && q && r==50 && (id==1034||id==1038))pair=id;
        prev=q && r==50?id:0;
    }
};
int flip(int w,int h){return s16(2*ts[w].ang-h);}
constexpr float fast=376.783966064453125f;
struct Test {
    int n=0,one=0,two=0,out=0,pair=0,ok=0;
    M b{},p{},v{},a{};
    void run(M m,bool via41,int j,bool trace=false){
        n++;
        M start=m,first{},last{};
        for(int k=1;k<=j+(via41?14:9);k++){
            Query o;int w=frame(m,o);
            if(trace){printf("%d %d %d",k,w,o.pair);m.print();puts("");}
            if(k==j){
                if(via41?(w!=1048&&w!=1050):(w!=1189&&w!=1190))return;
                one++;first=m;
            }else if(k==j+(via41?4:3)){
                if(via41?(w!=1187&&w!=1188):(w!=1042&&w!=1037))return;
                two++;
            }else if(via41&&k==j+7){
                if(w!=1041&&w!=1045)return;
            }else if(k==j+(via41?10:6)){
                if(w!=1189&&w!=1190)return;
                out++;last=m;
            }else if(w||o.pair){
                if(o.pair){
                    pair++;
                    if(w==-1 && m.x>=919){
                        if(!ok||m.x>a.x){b=start;p=first;v=last;a=m;}
                        ok++;
                    }
                }
                return;
            }
        }
    }
};
int main(int argc,char**argv){
    init();
    if(argc==7){
        M m{stof(argv[1]),-1820,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        m.f=floorAt(m.x,m.y,m.z,m.y);m.print();puts("");
        Test r;r.run(m,stoi(argv[6])==1041,stoi(argv[5]),true);
        return 0;
    }
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int t=0;t<16;t++){
        bool via41=t<8;
        int j=(t%8)/2+1,mode=t%2;
        Test r;
        for(int h=via41?-14048:-12848;h<=(via41?-14033:-12720);h++){
            if(!via41&&h%16!=-1&&h%16!=0)continue;
            int u=flip(1189,h);
            int a=via41?flip(1048,flip(1187,flip(1041,u))):flip(1190,flip(1042,u));
            float s=via41?fast-54+j:-(fast-42+j);
            for(int i=-2048;i<=2048;i++){
                float z=(via41?-3907.f:-5858.f)-j*.985f*s*cs(a)+i/32.f;
                auto &prior=ts[via41?1183:1037];
                float x=mode?(50-prior.o-prior.z*z)/prior.x:
                    (via41?1500.f:1866.f)-(j-.2f)*.985f*s*sn(a);
                M m{x,-1820,z,s,a,0};
                m.f=floorAt(x,m.y,z,m.y);
                if(!m.f||m.y< -2600||m.y> -1900)continue;
                r.run(m,via41,j);
            }
        }
        #pragma omp ordered
        {
            printf("%d %d %d %d %d %d %d %d %d",via41?1041:1042,j,mode,r.n,r.one,r.two,r.out,r.pair,r.ok);
            if(r.ok){r.b.print();r.p.print();r.v.print();r.a.print();}
            puts("");fflush(stdout);
        }
    }
}
