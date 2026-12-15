// Follow inputs from air-1044/starts.py and this study through the 3695 target.
// Stop at the first departure from the static deceleration model.
#include "../late-1042/search/motion.h"
constexpr float X=1781.3131103515625f,Z=-5630.57958984375f,S=314.6961669921875f;
int main(){
    init();
    int k,j,x,y,u,v,n;
    string name;
    M m;
    while(cin>>k>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        float cap=fabsf(m.s)-(3695-n);
        for(int t=n;t<=3695;t++){
            int w=t==n ? 0 : frame(m);
            if(w<0)break;
            float dist=hypotf(m.x-X,m.z-Z);
            if(t==3695 || dist<400 || (fabsf(m.s)>=S && dist<5000)){
                printf("%d %d %d %.9g %.9g",k,t,w,cap,dist);
                m.print();puts("");
            }
        }
    }
}
