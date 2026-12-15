// Controller states only. Score actual turns opposite 1190 against the 1041 setup.
#include "../late-1042/search/motion.h"
int main(){
    init();
    int k,j,x,y,u,v,n;
    string name;
    M m;
    while(cin>>k>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        for(int t=n+1;t<=3750;t++){
            int w=frame(m);
            if(w<0)break;
            if((w==1041 || w==1042 || w==1037 || w==1044) && m.s<0){
                M b=m;
                int turn=0;
                for(int l=1;l<=3 && !turn;l++)turn=frame(b);
                printf("%d %d %d %d",k,t,w,turn);
                m.print();b.print();puts("");
            }
        }
    }
}
