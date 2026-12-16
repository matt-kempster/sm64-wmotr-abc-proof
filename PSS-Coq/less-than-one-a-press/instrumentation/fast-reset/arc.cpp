// Supplied mouth states. Log upper contacts and sign-changing turns separately.
// A "probe" is a broad 903 followed by 1034 in the same quarter, without
// requiring equal query points. Replay candidates in the game before use.
#include "../late-1042/search/motion.h"
struct Watch{
    bool early=false,late=false,probe=false;
    int pair=0;
    void touch(int q,float radius,int w,float x,float z,float y){
        if(w==903)pair=1;
        if(w==1034&&pair==1)probe=true;
        if(q&&radius==50){
            if(w==1027||w==1031)late=true;
            if(w==1010||w==1018)early=true;
        }
    }
    void step(int q,float x,float y,float z,int f,float vx,float vz){pair=0;}
};
int main(){
    init();
    map<string,long long> total;
    map<string,tuple<int,int,int,int,M>> record;
    #pragma omp parallel
    {
        map<string,long long> count;
        map<string,tuple<int,int,int,int,M>> first;
        #pragma omp for schedule(dynamic)
        for(int x=-6819;x<=-5895;x+=42)
        for(int z=3710;z<=4066;z+=32)
        for(int a=-10240;a<=8192;a+=16){
            float y;
            int f=floorAt(x,-4587,z,y);
            if(f!=778&&f!=782)continue;
            M m{float(x),y,float(z),-360.783843994140625f,a,f};
            count["mouth"]++;
            string path;
            bool before=true,early=false,late=false;
            for(int u=1;u<=54;u++){
                Watch obs;
                int w=frame(m,obs);
                auto hit=[&](string k){
                    count[k]++;
                    if(!first.count(k))first[k]={x,z,a,u,m};
                };
                if(obs.probe)hit("probe"+path);
                if(!early&&obs.early){early=true;hit("touch1010/18"+path);}
                if(!late&&obs.late){late=true;hit("touch1027/31"+path);}
                if(w<0){
                    if(m.x>-1100&&m.x<1500&&m.z< -4700)hit("air"+path);
                    break;
                }
                if(!w)continue;
                if(before&&(w==770||w==772||w==779||w==783))continue;
                before=false;
                path+="."+to_string(w);
                if(w==1010||w==1018||w==1027||w==1031||w==1189||w==1038||w==1042)hit("turn"+path);
            }
        }
        #pragma omp critical
        for(auto &[k,v]:count){
            total[k]+=v;
            if(k=="mouth")continue;
            auto [x,z,a,u,m]=first[k];
            if(!record.count(k)||tie(x,z,a)<tie(get<0>(record[k]),get<1>(record[k]),get<2>(record[k])))record[k]=first[k];
        }
    }
    for(auto &[k,v]:total){
        cout<<k<<" "<<v;
        if(k!="mouth"){
            auto [x,z,a,u,m]=record[k];
            cout<<" "<<x<<" "<<z<<" "<<a<<" "<<u;
            m.print();
        }
        cout<<endl;
    }
}
