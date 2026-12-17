#include "../late-1042/search/motion.h"

struct Last {
    int q=0, floor=0, hit=0;
    void step(int i,float,float,float,int f,float,float){q=i;floor=f;}
    void touch(int,float,int id,float,float,float){hit=id;}
};

struct Summary {
    int drops=0, fast=0, highFast=0, above300=0, approaching=0;
    double closest=1e9, high=-1e9, fastest=0;
    map<int,int> fastFloor;
    void add(M m,int f){
        double dx=919.-m.x,dz=-5600.55-m.z;
        drops++;
        if(fabs(m.s)>=306){
            fast++;
            fastFloor[f]++;
            closest=min(closest,hypot(dx,dz));
            high=max(high,double(m.y));
            highFast+=m.y>=-2447;
        }
        if(m.y>=-2447){
            fastest=max(fastest,double(fabs(m.s)));
            if(fabs(m.s)>=300){
                above300++;
                if(m.s*(sn(m.a)*dx+cs(m.a)*dz)>0)approaching++;
            }
        }
    }
    void report(){
        cerr<<setprecision(10)<<"drops "<<drops<<" fast "<<fast<<" highFast "<<highFast
            <<" high300 "<<above300<<" approaching "<<approaching
            <<" closestFast "<<closest<<" highestFast "<<high<<" fastestHigh "<<fastest<<"\n";
        for(auto [f,n]:fastFloor)cerr<<"fast from "<<f<<" "<<n<<"\n";
    }
} stats;

void run(string name,int id,M m,int start){
    int w1=0,w2=0,w3=0;
    for(int k=start+1;k<=3795 && fabs(m.s)>=240;k++){
        Last f;
        int w=frame(m,f);
        if(w==-1){
            stats.add(m,f.floor);
            cout<<name<<" "<<id<<" "<<k<<" "<<f.q<<" "<<f.floor<<" "<<f.hit<<" "<<w1<<" "<<w2<<" "<<w3;
            m.print();
            cout<<" "<<m.s*sn(m.a)<<" "<<m.s*cs(m.a)<<"\n";
        }
        if(w<0)break;
        if(w>0){w1=w2;w2=w3;w3=w;}
    }
}

int main(int argc,char** argv){
    init();
    cout<<setprecision(10);
    for(int slot=1;slot<argc;slot++){
        string file=argv[slot];
        ifstream source(file);
        assert(source.good());
        string row,name;
        int i=0;
        while(getline(source,row)){
            istringstream s(row);
            M m{};
            int id,j,x,y,u,v,n;
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
                n=3611;
            }else if(file.find("/triple")!=string::npos || file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                n=3613;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s && (m.s==0 || fabs(m.s)>300));
            run(file,++i,m,n);
        }

        cerr<<"batch "<<file<<" "<<i<<endl;
    }
    stats.report();
}
