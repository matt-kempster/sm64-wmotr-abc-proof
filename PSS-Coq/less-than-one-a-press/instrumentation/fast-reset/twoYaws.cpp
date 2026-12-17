// Row 146. Supply facing only, once before 1135 and once after 1191.
// No in-game X, Z, action or speed substitution in this static comparison.
#include "../late-1042/search/motion.h"
struct Contacts {
    int last=0,pair=0;
    bool skip=true;
    void step(int,float,float,float,int,float,float){last=0;}
    void touch(int q,float r,int id,float,float,float){
        if(id==1041||id==1045)skip=false;
        if(last==903&&q&&r==50&&(id==1034||id==1038))pair=id;
        last=q&&r==50?id:0;
    }
};
struct Site {int change,h,time;M m;};
int main(){
    init();
    vector<Site> sites;
    M rear{-5782.5517578125f,-4587,6475,-383.7767333984375f,0,1795};
    int prefixes=0;
    for(int t=3608;t<=3636;t++){
        assert(frame(rear)==0);
        if(t<3614)continue;
        for(int a=954;a<=1274;a++){
            M m=rear;m.a=a;
            for(int k=t+1;k<=3678;k++){
                Contacts watch;
                int w=frame(m,watch);
                if(w<0||!watch.skip)break;
                if((k==3637&&(w==1135||w==1136)) ||
                   (k==3651&&(w==1008||w==1009)) ||
                   (k==3654&&(w==1205||w==1195)) ||
                   (k==3657&&w==1014) ||
                   (k==3661&&(w==1201||w==1202)) ||
                   (k==3671&&(w==1191||w==1192))){}
                else if(k<=3671&&(w||k==3637||k==3651||k==3654||k==3657||k==3661||k==3671))break;
                if(k==3671)prefixes++;
                if(k>=3671)sites.push_back({t,a,k,m});
            }
        }
    }
    cout<<prefixes<<" prefixes "<<sites.size()<<" sites "<<sites.size()*65536<<" yaw trials"<<endl;
    long pairs=0,hits=0;
    #pragma omp parallel for reduction(+:pairs,hits) schedule(dynamic,1)
    for(size_t i=0;i<sites.size();i++){
        auto s=sites[i];
        for(int h=-32768;h<=32767;h++){
            M m=s.m;m.a=h;
            for(int k=s.time+1;k<=3685;k++){
                Contacts w;
                int v=frame(m,w);
                if(!w.skip)break;
                if(w.pair){
                    pairs++;
                    if(v==-1&&m.x>=919&&m.s>0){
                        hits++;
                        #pragma omp critical
                        {printf("%d %d %d %d at %d pair %d",s.change,s.h,s.time,h,k,w.pair);m.print();puts("");}
                    }
                }
                if(v<0)break;
            }
        }
    }
    cout<<pairs<<" pair updates "<<hits<<" launches"<<endl;
}
