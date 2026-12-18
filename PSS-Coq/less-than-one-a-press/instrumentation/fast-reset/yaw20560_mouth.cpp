// Supplied ground states, not controller starts. Check whether the inverse
// yaw bin from 1201 permits 1135 as the first ordinary sign-changing turn.
#include "../late-1042/search/motion.h"

struct Probe {
    bool edge=false, hit=false;
    float minX=1e6f;
    void touch(int q,float r,int wall,float x,float z,float y){
        edge |= wall==770;
        hit |= wall==1135 || wall==1136;
    }
    void step(int q,float x,float y,float z,int floor,float vx,float vz){
        if(z<=-3660)minX=min(minX,x);
    }
};
struct Summary {
    map<int,long long> first;
    long long tested=0, seen770=0, touches=0, crossed=0;
    float minX=1e6f;
    M start{};
    void test(M m){
        M initial=m;
        Probe p;
        int w=0;
        for(int i=0;i<40 && !w;i++)w=frame(m,p);
        ++first[w];
        ++tested;
        seen770+=p.edge;
        touches+=p.hit;
        crossed+=p.minX<1e6f;
        if(p.minX<minX){minX=p.minX;start=initial;}
    }
    void add(const Summary &s){
        for(auto [w,n]:s.first)first[w]+=n;
        tested+=s.tested;
        seen770+=s.seen770;
        touches+=s.touches;
        crossed+=s.crossed;
        if(s.minX<minX){minX=s.minX;start=s.start;}
    }
    void show()const{
        cout<<"rows "<<tested<<" pushed770 "<<seen770<<" pushed1135or1136 "<<touches
            <<" proposed Z<=-3660 "<<crossed<<" min X "<<setprecision(10)<<minX<<" from";
        start.print();
        cout<<"\nfirst wall";
        for(auto [w,n]:first)cout<<" "<<w<<"="<<n;
        cout<<"\n";
    }
};
int main(){
    init();
    vector<float> speeds={359.683837890625f,360.783843994140625f,376.783966064453125f};
    for(int v=320;v<=390;v+=2)speeds.push_back(v);
    vector<Summary> rows(257);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<257;i++){
        float x=-6869+4*i;
        for(int z=3667;z<=4067;z+=4){
            float y;
            int f=floorAt(x,-4587,z,y);
            if(f!=778 && f!=782)continue;
            for(float v:speeds)for(int a=-2173;a<=-2158;a++)
                rows[i].test({x,y,float(z),-v,a,f});
        }
    }
    Summary all;
    for(auto &r:rows)all.add(r);
    all.show();
}
