// Supply a point a chosen number of movements before the first
// reflection and follow the path through the pair.
#include "../late-1042/search/motion.h"
struct Query {
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int w,float,float,float){
        if(prev==903 && q && r==50 && (w==1034||w==1038))pair=w;
        prev=q&&r==50?w:0;
    }
};
int flip(int w,int a){return s16(2*ts[w].ang-a);}
constexpr float fast=376.783966064453125f;
struct Path {
    int total=0,first=0,second=0,last=0,pairs=0,keep=0;
    int best=0;
    M start{},pt{},out{},air{};
    void test(M m,int j,bool via41,bool trace=false){
        total++;
        M b=m,one{},two{};
        for(int k=1;k<=j+(via41?10:6);k++){
            Query o;
            int w=frame(m,o);
            if(trace){printf("%d %d %d",k,w,o.pair);m.print();puts("");}
            if(k==j){
                if(via41 ? (w!=1187&&w!=1188) : (w!=1037&&w!=1042))return;
                ++first;one=m;
            }else if(via41&&k==j+3){
                if(w!=1041&&w!=1045)return;
                ++second;
            }else if(k==j+(via41?6:3)){
                if(w!=1190&&w!=1189)return;
                ++last;two=m;
            }else if(w||o.pair){
                if(o.pair){
                    ++pairs;
                    if(m.x>=919 && w==-1){
                        ++keep;
                        if(!best || m.x>air.x){start=b;pt=one;out=two;air=m;best=o.pair;}
                    }
                }
                return;
            }
        }
    }
};
int main(int argc,char** argv){
    init();
    if(argc==7){
        M m{stof(argv[1]),-1820,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        m.f=floorAt(m.x,m.y,m.z,m.y);
        m.print();puts("");
        Path r;r.test(m,stoi(argv[5]),stoi(argv[6]),true);return 0;
    }
    assert(argc==2);
    bool via41=stoi(argv[1])==1041;
    #pragma omp parallel for ordered schedule(dynamic,1)
    for(int t=0;t<12;t++){
        Path r;
        int j=t/3+1,mode=t%3;
        for(int h=via41?-14048:-12848;h<=(via41?-14033:-12720);h++){
            if(!via41&&h%16!=-1&&h%16!=0)continue;
            int k=flip(1189,h),a=flip(via41?1041:1042,k);
            if(via41)a=flip(1187,a);
            float s=via41?-(fast-58+j):fast-45+j;
            float x0=via41?2200.13f:1258.63f;
            float z0=via41?-4811.74f:-5375.25f;
            int prior=via41?1044:1190;
            float dx=s*sn(a),dz=s*cs(a);
            for(int i=-2560;i<=2560;i++){
                float z=z0-j*.98f*dz+i/16.f;
                float x=0;
                if(mode==0)x=x0-(j-.15f)*.98f*dx;
                else if(mode==1)x=(50-ts[prior].o-ts[prior].z*z)/ts[prior].x;
                else x=x0-(j-.45f)*.98f*dx;
                M m{x,-1820,z,s,a,0};
                m.f=floorAt(x,m.y,z,m.y);
                if(!m.f||m.y< -2600||m.y> -1900)continue;
                r.test(m,j,via41);
            }
        }
        #pragma omp ordered
        {
            printf("via%d steps %d mode %d trials %d first %d second %d last %d pair %d kept %d",via41?41:42,j,mode,r.total,r.first,r.second,r.last,r.pairs,r.keep);
            if(r.best){r.start.print();r.pt.print();r.out.print();r.air.print();}
            puts("");fflush(stdout);
        }
    }
}
