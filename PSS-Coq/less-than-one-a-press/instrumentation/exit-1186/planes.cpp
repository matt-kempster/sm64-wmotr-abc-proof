// Sample the two single-push planes at one 2^-11 Z increment.
#include "../late-1042/search/air.h"
struct Query {
    int q=0;
    bool seen=false,pair=false;
    void step(int i,float,float,float,int,float,float){q=i;seen=false;}
    void touch(int i,float r,int t,float,float,float){
        if(i && r==50 && t==1034 && seen)pair=true;
        seen=i && r==50 && t==903;
    }
};
bool finish(M m){
    bool first=false,second=false;
    for(int n=1;n<=14;++n){
        Query e;
        int w=frame(m,e);
        if(w<0)return w==-1 && first && second && e.pair && m.x>=919;
        if(w){
            if(w==1041 && !first)first=true;
            else if(w==1189 && first && !second)second=true;
            else return false;
        }
    }
    return false;
}
int main(){
    init();
    for(int f:{1186,1044}){
        auto &t=ts[f];
        const int lo=(f==1186?-4818:-4716)*2048,hi=(f==1186?-4038:-4023)*2048;
        #pragma omp parallel for schedule(dynamic,1024)
        for(int n=lo;n<=hi;n++){
            float z=n/2048.f;
            float x=(50-t.o-t.z*z)/t.x;
            M a{x,0,z,f==1186?319.6961669921875f:-322.6961669921875f,f==1186?-20519:-11597,0};
            if(!road(a))continue;
            M b=a;
            if(f==1044 && (frame(b)!=0 || frame(b)!=0 || frame(b)!=1186))continue;
            if(finish(b)){
                #pragma omp critical
                {printf("%d %d",f,n);a.print();b.print();puts("");}
            }
        }
    }
}
