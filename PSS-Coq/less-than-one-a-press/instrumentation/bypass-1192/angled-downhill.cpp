// Follow only controller starts with a nonzero yaw after C-up. Record westbound
// approaches near T11 and the most recent three sign-changing wall contacts.
#include "../late-1042/search/motion.h"

struct Path {
    bool outer=false, pair=false, correction=false;
    void step(int,float,float,float,int,float,float){outer=false;}
    void touch(int q,float r,int w,float,float,float){
        if(q && r==50 && outer && w==1034)pair=true;
        outer=q && r==50 && w==903;
        correction=true;
    }
};

int main(){
    ios::sync_with_stdio(false);
    init();
    int id,j,x,y,u,v,n;
    string name;
    M m;
    int starts=0,angles=0,pairs=0;
    while(cin>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        starts++;
        if(m.a==0)continue;
        angles++;
        int h0=0,h1=0,h2=0,t0=-1,t1=-1,t2=-1,last1192=-1;
        float speed1192=0;
        for(int k=n+1;k<=3795 && fabs(m.s)>=200;k++){
            M prev=m;
            Path p;
            int w=frame(m,p);
            if(p.pair){
                pairs++;
                printf("pair %d %d %d\n",id,k,w);
            }
            if(prev.x>=993 && m.x<993 && prev.z<-4800 && prev.z>-6800){
                float vx=copysignf(fabsf(prev.s)-1,prev.s)*sn(prev.a);
                float vz=copysignf(fabsf(prev.s)-1,prev.s)*cs(prev.a);
                double z=prev.z+(993.-prev.x)*(m.z-prev.z)/(m.x-prev.x);
                printf("cross %d %d %d %d %d %d %d %d %d %d %.9f %.9g %.9g",
                       id,k,t0,h0,t1,h1,t2,h2,w,p.correction,z,vx,vz);
                prev.print();m.print();printf(" %d %.9g\n",last1192,speed1192);
            }
            if(w<0)break;
            if(w==1192){last1192=k;speed1192=m.s;}
            if(w>0){
                h0=h1;h1=h2;h2=w;t0=t1;t1=t2;t2=k;
            }
        }
    }
    fprintf(stderr,"starts %d nonzero %d pairs %d\n",starts,angles,pairs);
}
