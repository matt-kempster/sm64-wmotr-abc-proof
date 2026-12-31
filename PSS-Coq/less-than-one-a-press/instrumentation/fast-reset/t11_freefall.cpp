// T11 inverse with fixed-facing freefall and optional earlier air slide.
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Need assertions and binary32 arithmetic"
#endif
#define TWIN1510_LIBRARY
#include "twin1510.cpp"
// See docs/twin-entry.md.  We give freefall the full +/-10 lateral
// movement and accept any raw landing depth through 79.02.  A surviving
// approach would still need the correct grounded action and slide vector.
namespace arrive {
using namespace twin;
// Row land1510 in t11-cuboids.csv. All signed angles in the same bin.
const twin::Test target={{{993.0001220703125f,993.024169921875f},-2369.000244140625f,{-5614.0986328125f,-5614.00048828125f}},
                  {307.64044189453125f,307.640472412109375f},-14224,-14209};
// Give the full sideways allowance in both directions independently.
// Only r-m turns are available before the last m freefall updates.
Vec motion(twin::Test g,int r,int m){
    int yaw=513*max(0,r-m);
    I speed=g.speed+I(-.16f,2.86f)*float(r);
    I x=late::empty,z=x,side=r<m?I(-10,10):I(0);
    for(int a=(g.a0-yaw)&~15;a<=g.a1+yaw;a+=16){
        x=hull(x,speed*sn(a)+side*cs(a));
        z=hull(z,speed*cs(a)+side*sn(a));
    }
    return {x*.25f+I(-.003f,.003f),z*.25f+I(-.003f,.003f)};
}

V invert(twin::Test g,int q,int n,int m,I fall,I depth,int end){
    int k=0;
    Step p=g.goal;
    p.y=p.y-depth;
    V v={p};
    for(int r=0;r<end;r++){
        Vec dir=motion(g,r,m);
        int changes=513*max(0,r-m);
        int a=g.a0-changes,b=g.a1+changes;
        I dy=I(r)-fall;
        dy.l=max(dy.l,-18.75f);dy.h=max(dy.h,-18.75f);
        for(int i=0;i<(r?4:q);i++){
            float tol=k<4?.8f:4.f;
            if(r<m){
                // The lower wall alone can fail the ledge test and
                // allow passage. Require only the upper hit to be safe.
                v=full(full(v,30,50,tol,a,b),150,50,tol,a,b,r>0);
            }else v=twin::air(v,k,r,a,b);
            V tmp;
            for(auto u:v){
                u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
                crop(u);if(!valid(u))continue;
                if(i+1<(r?4:q)){if(!freeAir(u))continue;}

                insert(tmp,u);
            }
            k++;
            v=tmp;
            if(i+1==(r?4:q)){
                v=full(full(v,30,24,tol,a,b),60,50,tol,a,b);
                if(r+1<n){
                    tmp.clear();for(auto u:v)if(freeAir(u))insert(tmp,u);
                    v=tmp;
                }
            }
            if(v.empty())return {};
            if(v.size()>64)v={twin::hull(v)};
        }
    }
    return v;
}
// A fresh timed drop, including either set of body pushes.  The existing
// origin() allowance is (speed+1)/4+.05.  Use 130 on each axis.
V launch(Step p){
    constexpr float speed=518.8f;
    static_assert((speed+1)*.25f+.05f==130.f);
    return origin(p,speed);
}
void intersect(twin::Summary &c,Step p,bool rebound){
    V start=rebound?V{p}:launch(p);
    for(auto b:start)for(auto &t:tiles)if(t.b.y.meets(b.y)){
        if(rebound&&ts[t.id].y<.9848077f)continue;
        auto z=cut(t.b,b);
        if(valid(z))c.save(z,t.id);
    }
}
void nearTest(twin::Summary &c,int q,int n,int m,I fall,I dep,bool rebound=false){
    ++c.cells;
    for(auto p:invert(target,q,n,m,fall,dep,n))intersect(c,p,rebound);
}

void nearCases(){
    twin::Summary all[36*9],out;
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for(int i=0;i<36*9;i++){
        int q=i%4+1,n=i/4%9+1,m=i/36+1;
        if(m>n)continue;
        for(I h:{I(0,14),I(14,66),I(66,75),I(75,78),I(78,79.02f)}){
            nearTest(all[i],q,n,m,n-1,h);
            for(int j=0;j<=9;j++)nearTest(all[i],q,n,m,I(n-1)-I(j,min(9.375f,j+1.f)),h,true);
        }
    }
    for(auto &c:all)out.merge(c);
    out.print("1..9");
    assert(out.cells==9900&&!out.open);
}
struct Gap{int m,q;float lo,hi,d,e;};
// Continue from 9 updates before landing. Because the incoming headings
// have to be within the turn budget, P=2X-Z increases backwards on the
// short residual legs. Beyond the cut P never needs to exceed 10950.
bool room(Step &s){
    if(axis(s)>10950.)return false;
    s.x.h=min(s.x.h,(10950.f+s.z.h)*.5f+.002f);
    s.z.l=max(s.z.l,2*s.x.l-10950.f-.002f);
    return valid(s);
}
void extra(twin::Summary &result,Gap gap,int m,V v){
    auto [suffix,q,lo,hi,d,e]=gap;
    I fall={lo,hi};
    V cur;
    for(auto a:v)if(room(a))insert(cur,a);
    v=cur;
    ++result.cells;
    // A landing with uncapped fall coordinate in [lo,hi] can follow
    // at most hi+1+9.375 air movements, including the landing.
    assert(hi<=12.f);
    for(int r=9;r+1<=hi+10.375f&&v.size();r++){
       Vec dir=motion(target,r,m);
       int yaw=513*max(0,r-m);
       int a=target.a0-yaw,b=target.a1+yaw;
       I dy=I(r)-fall;
       for(int i=0;i<4&&v.size();i++){
          if(r<m)v=full(full(v,30,50,5,a,b),150,50,5,a,b,true);
          else v=twin::air(v,36,r,a,b);
          V tmp;
          for(auto u:v){
            u.x=u.x-dir.x;u.z=u.z-dir.z;u.y=u.y-dy+I(-.002f,.002f);
            crop(u);if(!room(u))continue;
            if(i<3&&!freeAir(u))continue;
            insert(tmp,u);
          }
          v=tmp;
          if(v.size()>48)v={twin::hull(v)};
       }
       v=full(full(v,30,24,5,a,b),60,50,5,a,b);
       V tmp;
       for(auto p:v){
           if(!room(p))continue;
           if(r+1>=m && lo<=r && r<=hi+9.375f){
               if(r<=hi)intersect(result,p,false);
               intersect(result,p,true);
           }
           if(freeAir(p))insert(tmp,p);
       }
       v=tmp;
       if(v.size()>48)v={twin::hull(v)};
    }
}
// n>=10. Invert exactly the last nine updates, including the partial
// landing movement. At fall>=26.75 all nine are already terminal.
// The 9th class m>=9 has the same final nine movements for every m.
void longCases(){
    constexpr int L=28*4;
    twin::Summary out[9*L],extraLeg[9*L];
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for(int i=0;i<9*L;i++){
        int q=i%4+1,d=i/4%28-1,m=i/L+1;
        float w=(d>=4&&d<=10)?.5f:1.f;
        for(I h:{I(0,14),I(14,66),I(66,75),I(75,78),I(78,79.02f)})
        for(float f=d;f<d+1;f+=w){
            auto v=invert(target,q,10,m,{f,f+w},h,9);
            ++out[i].cells;
            double p=1e9;
            for(auto a:v)p=min(p,axis(a));
            out[i].least=min(out[i].least,p);
            if(p>10950)continue;
            ++out[i].split;
            Gap g{m,q,f,f+w,h.l,h.h};
            if(m==9){
                for(int t=9;t<=f+w+10.375f;t++)extra(extraLeg[i],g,t,v);
            }else extra(extraLeg[i],g,m,v);
        }
    }
    twin::Summary total,left;
    for(int m=1;m<=9;m++){
        twin::Summary c,s;
        for(int i=(m-1)*L;i<m*L;i++){
            c.merge(out[i]);s.merge(extraLeg[i]);
        }
        total.merge(c);left.merge(s);
        printf("last freefall movements %d%s  %d checks  P>=%.6f  residual %d  extensions %d  support hits %d\n",
               m,m==9?"+":"",c.cells,c.least,c.split,s.cells,s.open);
    }
    printf("10+ checks %d  residual %d  extensions %d  support hits %d\n",
           total.cells,total.split,left.cells,left.open);
    assert(total.cells==6300&&total.split==142&&left.cells==519&&!left.open);
}
void controls(){
    // Known air-slide feet and velocity, followed by a neutral last
    // movement. Grant that same zero-lateral movement to freefall.
    Step incoming={1596.456177f,-2270.000244f,-5740.785645f};
    for(int m=0;m<=2;m++)assert(contains(invert(target,4,2,m,13,1,2),incoming));
    // A lower-wall-only contact is permitted to pass in freefall.
    Step under={1068.2669677734375f,-2440,-5629.81396484375f};
    assert(contains(invert(target,1,1,1,0,70.999755859375f,1),under));
    // Changing the final facing changes the earlier movement envelope.
    auto v=motion(target,1,2);
    assert(v.x.l< -75&&v.x.h> -75&&v.z.l<14&&v.z.h>17);
    for(int a=target.a0;a<=target.a1;a++){
        assert(sn(a+16384)==cs(a)&&cs(a+16384)==-sn(a));
    }
    for(int up:{30,60}){
        Inverse b;
        b.run(target.goal,up,up==60?50:24,.25f,0,0);
        assert(b.contacts.empty());
    }
    puts("Controls retained both neutral air updates, the below-road quarter and the lateral allowance.");
}
}
int main(){
    setup();alt::indexBlocks();
    for(const auto& t:ts)if(t.id&&abs(t.y)<.01f)
        assert(abs(t.o)<20000&&abs(t.x)<1.001&&abs(t.z)<1.001);
    for(float r:{50.f,24.f})twin::Barrier{r,10550}.check(-6000,3200);
    arrive::controls();launch1585::build();
    arrive::nearCases();arrive::longCases();
}
