// Alternate controller prefixes. No position or speed changes.
#include "../late-1042/search/motion.h"
struct Q {
    bool deny=false,pair=false,prev=false;
    void step(int,float,float,float,int,float,float){prev=false;}
    void touch(int q,float r,int i,float,float,float){
        deny|=i==1041||i==1045;
        if(prev&&q&&r==50&&(i==1034||i==1038))pair=true;
        prev=q&&r==50&&i==903;
    }
};
int main(int argc,char **argv){
    init();assert(argc==2);
    ifstream in(argv[1]);assert(in);
    vector<pair<int,M>> rows;
    int id;M a;
    while(in>>id>>a.x>>a.y>>a.z>>a.s>>a.a>>a.f){
        if(a.s> -383.3f||a.x< -5973||a.x> -5767)continue;
        bool ok=true;
        for(int j=3608;j<=3629;j++)if(frame(a)){ok=false;break;}
        if(ok)rows.emplace_back(id,a);
    }
    long trials=0,arrived=0,checked=0,launches=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:trials,arrived,checked,launches)
    for(size_t i=0;i<rows.size();i++){
        auto [key,b]=rows[i];
        for(int t=3629;t<=3631;t++){
            if(t>3629&&frame(b))break;
            for(int h=1000;h<=1274;h++){
                ++trials;
                M m=b;m.a=h;
                for(int k=t+1;k<=3674;k++){
                    Q q;int w=frame(m,q);
                    if(w<0||q.deny)break;
                    if(k==3637&&(w==1135||w==1136)){}
                    else if(k==3651&&(w==1008||w==1009)){}
                    else if(k==3654&&(w==1205||w==1195)){}
                    else if(k==3657&&w==1014){}
                    else if(k==3661&&(w==1201||w==1202)){}
                    else if(k==3671&&(w==1191||w==1192)){}
                    else if(w||k==3637||k==3651||k==3654||k==3657||k==3661||k==3671)break;
                    if(k!=3674)continue;
                    ++arrived;
                    if(hypot(m.x-1579,m.z+5380)>30)continue;
                    for(int j=-7488;j<=-7328;j+=16)for(int f:{j,j+14,j+15}){
                        ++checked;
                        M u=m;u.a=f;Q watch;
                        if(frame(u,watch)||frame(u,watch)!=1189)continue;
                        if(frame(u,watch)||frame(u,watch)||frame(u,watch))continue;
                        if(frame(u,watch)==-1&&watch.pair&&u.x>=919&&!watch.deny){
                            ++launches;
                            #pragma omp critical
                            {printf("%d %d %d %d",key,t,h,f);b.print();m.print();u.print();puts("");}
                        }
                    }
                }
            }
        }
    }
    printf("rows %zu trials %ld arrived %ld checked %ld launches %ld\n",rows.size(),trials,arrived,checked,launches);
}
