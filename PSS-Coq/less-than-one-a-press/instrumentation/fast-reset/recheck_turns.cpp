// Independent C++ cross-check. Reuse local JP movement and walk enumeration, not the JS calculator.
#define main unused_scanner
#include "rory_approach.cpp"
#undef main
int main(){
    init();
    for(string tag:{"held","up"}){
        ifstream file("../west1193/"+tag);
        int j,k,t,total=0,zone=0,drops=0,down=0,passed=0;
        M m;
        while(file>>j>>k>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
            total++;
            int last=0;
            for(t++;t<=3800 && fabsf(m.s)>=240;t++){
                int w=frame(m);
                if(w==1188 && last==1193)passed++;
                if(w>0)last=w;
                if(m.y>=-2024 && m.x>=1100 && m.x<=2500 && m.z>=-3000 && m.z<=-1300){
                    zone++;
                    drops+=w==-1;
                    down+=m.s*cs(m.a)<0;
                }
                if(w<0)break;
            }
        }
        assert(total==161 && passed==96 && zone==329 && drops==150 && down==0);
        cout<<tag<<" starts "<<total<<" 1193->1188 "<<passed<<" zone "<<zone<<" drops "<<drops<<" downhill "<<down<<endl;
    }
    auto seeds=inputs();
    assert(seeds.size()==1381711);
    int turns=0,west=0,directwest=0,fast=0,a=0,b=0,fastwest=0;
    #pragma omp parallel for schedule(dynamic,128) reduction(+:turns,west,directwest,fast,a,b,fastwest)
    for(int j=0;j<(int)seeds.size();j++){
        M m=seeds[j].m;
        int last=0;
        for(int t=seeds[j].t+1;t<=3795&&fabsf(m.s)>=260;t++){
            int w=frame(m);
            if(w<0)break;
            if(w==1184){
                turns++;
                bool toward=m.s*sn(m.a)<0;
                if(toward){
                    west++;
                    if(last==1026)directwest++;
                }
                if(fabsf(m.s)>=306){
                    fast++;
                    int yaw=s16(m.a+(m.s<0?32768:0));
                    a+=yaw==5434;
                    b+=yaw==8508;
                    fastwest+=toward;
                }
            }
            if(w>0)last=w;
        }
    }
    assert(turns==37005 && west==2324 && directwest==0);
    assert(fast==11243 && a==6874 && b==4369 && fastwest==0);
    cout<<"1184 turns "<<turns<<" west "<<west<<" directwest "<<directwest<<" fast "<<fast<<" 5434 "<<a<<" 8508 "<<b<<" fastwest "<<fastwest<<endl;
}
