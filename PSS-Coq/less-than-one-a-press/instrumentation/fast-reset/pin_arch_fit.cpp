// Match the JP touchdown coordinates, starting at the measured sample 532.
// Candidate generation only. The replay checks camera, floors and objects.
#include "../late-1042/search/motion.h"
constexpr int facing=-28708, cam=4051;
constexpr float X=1462.2501220703125f, Z=-2784.9384765625f;
struct Pad { int i,j;float push,side; };
Pad pad(int i,int j){
    auto raw=[](int t)->float{return t<=-8?t+6:t>=8?t-6:0;};
    float x=raw(i),y=raw(j),mag=sqrtf(x*x+y*y);
    if(mag>64.f){x*=64.f/mag;y*=64.f/mag;mag=64.f;}
    float f=(mag/64.f)*(mag/64.f);
    int a=angle(-y,x)+cam-facing;
    return {i,j,f*cs(a)*1.5f,f*sn(a)*10.f};
}
struct Flight {
    float x=1545.6351318359375f,z=-2547.88134765625f,v=58.744014739990234f;
    void move(Pad p,int q){
        v=v-.35f+p.push-1;
        float dx=v*sn(facing)+p.side*sn(facing+16384);
        float dz=v*cs(facing)+p.side*cs(facing+16384);
        while(q--){x+=dx*.25f;z+=dz*.25f;}
    }
};
int main(){
    map<pair<float,float>,Pad> unique;
    for(int i=-128;i<128;i++)for(int j=-128;j<128;j++){
        auto p=pad(i,j);
        unique.emplace(make_pair(p.push,p.side),p);
    }
    unordered_map<int,vector<Pad>> bins;
    auto key=[](float x,float z){return int(floorf(x*256))*8192+int(floorf(z*256));};
    for(auto [a,p]:unique){
        float dx=p.push*sn(facing)+p.side*sn(facing+16384);
        float dz=p.push*cs(facing)+p.side*cs(facing+16384);
        bins[key(dx*.5f,dz*.5f)].push_back(p);
    }
    mt19937 rng(1541);
    auto pick=[&](int a,int b){return a+int(rng()%(b-a+1));};
    int hits=0;
    for(int i=0;i<60000000;i++){
        Flight f;
        vector<Pad> history;
        for(int k=0;k<4;k++){
            auto p=pad(pick(32,60),pick(9,34));
            f.move(p,4); history.push_back(p);
        }
        float dx=X-f.x-(f.v-.35f-1)*sn(facing)*.5f;
        float dz=Z-f.z-(f.v-.35f-1)*cs(facing)*.5f;
        if(fabsf(dx)>5.1f||fabsf(dz)>5.1f)continue;
        int id=key(dx,dz);
        for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++){
            auto r=bins.find(id+8192*a+b);
            if(r==bins.end())continue;
            for(auto p:r->second){
                Flight h=f;h.move(p,2);
                if(h.x!=X||h.z!=Z)continue;
                printf("trial %d v %.9g side %.9g",i,h.v,p.side);
                for(auto z:history)printf(" (%d,%d)",z.i,z.j);
                printf(" (%d,%d)\n",p.i,p.j);
                if(++hits>=8)return 0;
            }
        }
    }
    return hits==0;
}
