// Try two constant stick directions relative to facing. Invert the
// velocity to propose a post-rebound position, then require the real
// collision calculator to reproduce the landing position, yaw and speed.
#define PIN_SHIFT_FLIGHT_LIBRARY
#include "pin_shift_flight.cpp"
namespace verify1541 {
struct Window { int i,n,q,f;float l,h,y,v,a,b; };
struct Stats {
    int tried=0,contact=0,match=0,hit=0;
    float best=1e6;
};
void search(const char* path,bool aligned){
    map<pair<int,int>,vector<Window>> windows;
    ifstream input(path);assert(input);
    string line;
    while(getline(input,line)){
        Window r;
        if(sscanf(line.c_str(),"age %d n %d q %d floor %d cells %*d x[%f,%f] y[%f,%f] z[%f,%f]",
                  &r.i,&r.n,&r.q,&r.f,&r.l,&r.h,&r.y,&r.v,&r.a,&r.b)==10)
            windows[{r.n,r.q}].push_back(r);
    }
    assert(!windows.empty());
    float tx=aligned?1494.f:1505.00048828125f,tz=aligned?-2786.f:-2785.99951171875f;
    float tv=aligned?291.265625f:290.949981689453125f;
    int tyaw=aligned?-23216:-23584;
    Stats stat[2048]{};long long total=0;
    for(auto& [timing,list]:windows){
        auto [n,q]=timing;
        for(int split=0;split<=n;split++)
        for(int d=0;d<=32768;d+=512)for(int e=0;e<=32768;e+=256){
            total++;
            auto stick=[&](int j){return j<=split?d:e;};
            float x=tx,z=tz,s=tv;
            int yaw=tyaw;
            bool possible=true;
            for(int j=n+1;j>0;j--){
                int a=stick(j);
                // Explicit quarter additions reduce inverse rounding errors.
                for(int k=j==n+1?q:4;k>0;k--){
                    x-=s*sn(yaw)*.25f;z-=s*cs(yaw)*.25f;
                }
                float w=512.f*sn(a);
                int old=s16(yaw-int(w));
                if(s16(int(old+w))!=yaw)old=s16(old-1);
                if(s16(int(old+w))!=yaw)old=s16(old+2);
                if(s16(int(old+w))!=yaw){possible=false;break;}
                yaw=old;s=(s+1-1.5f*cs(a))+.35f;
            }
            if(!possible)continue;
            for(auto &r:list){
                if(x<r.l||x>r.h||z<r.a||z>r.b||!ts[r.f].contains(x,z))continue;
                float h,ground=ts[r.f].floor(x,z);
                if(ground<r.y||ground>r.v||floorAt(x,ground,z,h)!=r.f)continue;
                Stats &st=stat[r.f];st.tried++;
                Air m{{x,h,z,s,yaw,r.f}};m.t=m.bounce=r.i;m.vy=min(37.5f,2.f*r.i);
                bool good=true;
                for(int j=1;j<=n;j++)if(m.test(stick(j))!=1){good=false;break;}
                if(!good||m.test(stick(n+1))!=-3||m.m.f!=1541)continue;
                st.contact++;
                if(m.m.x!=tx||m.m.z!=tz||m.m.s!=tv||m.m.a!=tyaw)continue;
                st.match++;
                printf("contact %d %d %.9g %.9g %.9g %d\n",r.f,r.i,x,z,s,yaw);
                bool hit=stage({{tx,tz,tv,0,tyaw,-3376},18,13344,11760,7904,12240},ideal)==5;
                st.hit+=hit;
                if(s<st.best) {
                    st.best=s;
                    printf("match %d i%d n%d q%d directions%d,%d split%d %.9g %.9g %.9g %.9g %d hit%d\n",
                           r.f,r.i,n,q,d,e,split,x,h,z,s,yaw,hit);
                }
            }
        }
    }
    printf("trials %lld\n",total);
    for(int j=0;j<2048;j++)if(stat[j].tried){
        auto &a=stat[j];
        printf("floor %d tested%d landed%d exact%d box%d speed%.9g\n",j,a.tried,a.contact,a.match,a.hit,a.best);
    }
}
}
int main(int argc,char**argv){
    assert(argc==3);
    init();indexCeilings();
    verify1541::search(argv[1],false);
    verify1541::search(argv[2],true);
}
