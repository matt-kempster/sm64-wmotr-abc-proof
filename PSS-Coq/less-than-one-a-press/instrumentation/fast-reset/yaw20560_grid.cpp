// Supplied mouth positions for the short 1201 route.
#include "../late-1042/search/motion.h"
int main(){
    init();
    vector<int> order={770,779,770,779,783,1129,1209,1054,1156,997,1195,1014,1201};
    for(int low:{358,320,300}){
        int high=low==358?380:(low==320?357:319);
        long n[14]={};
        M best[14]={};
        #pragma omp parallel for schedule(dynamic)
        for(int speed=low;speed<=high;speed++){
            long count[14]={};
            M witness[14]={};
            for(int x=-6869;x<=-5845;x+=8)for(int z=3667;z<=4067;z+=8){
                float y;
                int f=floorAt(x,-4587,z,y);
                if(f!=778 && f!=782)continue;
                for(int a:{-7917,-7902}){
                    M p{float(x),y,float(z),-float(speed),a,f},m=p;
                    int match=0;
                    count[0]++;
                    witness[0]=p;
                    for(int j=0;j<85;j++){
                        int wall=frame(m);
                        if(!wall)continue;
                        if(wall!=order[match])break;
                        count[++match]++;
                        witness[match]=p;
                        if(match==13)break;
                    }
                }
            }
            #pragma omp critical
            for(int i=0;i<=13;i++){
                n[i]+=count[i];
                if(count[i] && speed>abs(best[i].s))best[i]=witness[i];
            }
        }
        cout<<low<<" to "<<high;
        for(int i=0;i<=13;i++)if(n[i]){
            cout<<" orderPrefix "<<i<<" n="<<n[i]<<" fastest";
            best[i].print();
        }
        cout<<endl;
    }
}
