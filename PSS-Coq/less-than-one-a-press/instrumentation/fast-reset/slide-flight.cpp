// Generated ground-state survey. Grant high-speed braking in the chute.
// Reuse the local PSS road model, with braking and the first slide update.
#include "../late-1042/search/motion.h"

struct Stats {
    long long first=0,bad=0,checks=0,drops=0,air=0,outer=0;
    int high=INT_MIN;
    double best=-1e9;
    M before{},at{},root{};
    float dx,dz; int stick=0;
    map<int,long long> stop;
};
Stats stats[2];
int movement(M &p,float dx,float dz,int trial,Stats& stat,M root){
    float h;
    int w=0, f=p.f;
    bool crossing=false;
    M orig=p;
    for(int q=1;q<=4;q++){
        p.x+=ts[f].y*(.25f*dx);
        p.z+=ts[f].y*(.25f*dz);

        if(trial && !crossing && orig.z> -3761 && p.z<=-3761 && p.x<-6300){
            crossing=true;
            stat.outer++;
            stat.high=max(stat.high,p.a);
            if(double(-p.x)>stat.best){
                stat.best=-p.x;stat.at=p;stat.before=orig;stat.root=root;
                stat.dx=dx;stat.dz=dz;stat.stick=trial;
            }
        }
        wall(p.x,p.y+30,p.z,24,q);
        w=wall(p.x,p.y+60,p.z,50,q);
        f=floorAt(p.x,p.y,p.z,h);

        if(!f)return -2;
        p.f=f;
        if(p.y>h+100)return -1;
        p.y=h;
    }
    if(w){
        int diff=abs(int(s16(ts[w].ang-p.a)));
        if(diff<0x2aaa||diff>0x5555)return w;
    }
    return 0;
}
void trial(M root,Stats &st,int detail=0){
    M p=root;
    float h;
    p.f=floorAt(p.x,p.y,p.z,h);
    if(!p.f||fabs(p.y-h)>150){st.bad++;return;}
    p.y=h;
    st.first++;
    for(int k=1;k<=48;k++){
        if(detail && k==24){
            // Matched JP state after 3659 on the late east-brake route.
            assert(p.x==-6587.7294921875f && p.z==-3497.369140625f && p.y==-3782.51318359375f);
            assert(p.s==-323.501220703125f && p.f==1416);
        }
        wall(p.x,p.y+60,p.z,50,0);
        wall(p.x,p.y+30,p.z,24,0);
        p.f=floorAt(p.x,p.y,p.z,h);
        if(!p.f){st.bad++;return;}
        auto &t=ts[p.f];
        float slope=sqrtf(t.x*t.x+t.z*t.z);
        p.s+=.4f;
        if(t.y<.9998477f)p.s+=abs(int(s16(t.ang-p.a)))<16384? 5.3f*slope:-5.3f*slope;
        float vx=p.s*sn(p.a),vz=p.s*cs(p.a);

        if(p.z<-2950){
            for(int j=0;j<=16;j++){
                float side=j==16?0:sn(j*4096);
                float loss=j==16?.98f:.98f+.02f*cs(j*4096);
                float dx=vx+vz*side*.05f, dz=vz-dx*side*.05f;
                float old=sqrtf(vx*vx+vz*vz),next=sqrtf(dx*dx+dz*dz);
                dx=(dx*old/next+10.f*slope*sn(t.ang))*loss;
                dz=(dz*old/next+10.f*slope*cs(t.ang))*loss;
                M m=p;
                st.checks++;
                if(movement(m,dx,dz,j+1,st,root)==-1){
                    if(!st.air){printf("air %d ",j);root.print();p.print();m.print();printf("\n");}
                    st.air++;
                }
            }
        }
        int w=movement(p,vx,vz,0,st,root);
        if(w || p.s> -275){
            st.stop[w]++;
            if(w==-1)st.drops++;
            return;
        }
    }
}
void report(Stats &s){
    printf("starts %lld bad %lld drops %lld B %lld air %lld west %lld high %d X %.9f\n",s.first,s.bad,s.drops,s.checks,s.air,s.outer,s.high,-s.best);
    printf("best ");s.root.print();s.before.print();s.at.print();printf(" d %f %f stick %d\n",s.dx,s.dz,s.stick);
    for(auto& [w,n]:s.stop)printf("%d=%lld ",w,n);puts("");
}
int main(){
    init();
    Stats check;
    trial(M{-5955.38818359375f,-4562.81640625f,3814.296142578125f,-345.595611572265625f,2478,782},check,1);
    assert(check.stop[1136]==1);
    for(int i=0;i<2;i++){
        auto &st=stats[i];
        for(int a=(i?0:-8000);a<(i?8000:0);a+=64)
        for(int x=-6819;x<=-5895;x+=33)
        for(int z=3700;z<=4050;z+=25)
        for(int v=325;v<=385;v+=10)
            trial(M{float(x),-4587.f,float(z),-float(v),a,0},st);
        report(st);
    }
}
