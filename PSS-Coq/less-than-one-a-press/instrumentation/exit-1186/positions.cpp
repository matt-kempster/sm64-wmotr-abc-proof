// Record every ground push involving the 1186 plane on the sampled approaches.
#include "../late-1042/search/motion.h"
struct Hit {
    bool a=false,b=false;
    void step(int,float,float,float,int,float,float){}
    void touch(int,float,int w,float,float,float){a|=w==1186;b|=w==1185;}
};
int main(){
    init();
    int id,j,x,y,u,v,n;
    string name;
    M m;
    while(cin>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        for(int k=n+1;k<=3795;k++){
            M before=m;
            Hit h;
            int w=frame(m,h);
            if(h.a || h.b || (fabs(m.x-2201.92f)<100 && fabs(m.z+4782.8f)<100)){
                printf("%d %d %d %d %d",id,k,w,h.a,h.b);
                before.print();m.print();puts("");
            }
            if(w<0)break;
        }
    }
}
