#define PIN_FEED_INVERSE_LIBRARY
#include "pin_feed_inverse.cpp"
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

// Retain every integer floor query consistent with an earlier airborne
// quarter, or with a ground step leaving by more than 100. A first hit
// at both Y endpoints must also win between them since floor eligibility
// is monotone in the integer Y. Skip this filter on large boxes.
bool crop1597(Step &p,float gap){
    if((p.x.w()+2)*(p.z.w()+2)>100000)return true;
    I ox(1e6,-1e6),oy=ox,oz=ox;
    for(int x=int(p.x.l);x<=int(p.x.h);x++)
    for(int z=int(p.z.l);z<=int(p.z.h);z++){
        float h=0,h1=0;
        auto keep=[&](I y,float h){
            if(y.h<=h+gap||y.l+160.f>=ceiling(x,z,h))return;
            ox=hull(ox,I(x<1?x-1:x,x+1));oz=hull(oz,I(z<1?z-1:z,z+1));oy=hull(oy,I(max(y.l,h+gap),y.h));
        };
        int a=floorAt(x,p.y.l,z,h),b=floorAt(x,p.y.h,z,h1);
        if(a==b){if(a)keep(p.y,h);continue;}
        for(int i=int(p.y.l);i<=int(p.y.h);i++)if(floorAt(x,i,z,h))keep({max(p.y.l,i-1.f),min(p.y.h,i+1.f)},h);
    }
    if(ox.l>ox.h)return false;
    p={{max(p.x.l,ox.l),min(p.x.h,ox.h)},oy,{max(p.z.l,oz.l),min(p.z.h,oz.h)}};
    return true;
}

#ifdef PSS_INCOMING1597_LIBRARY
bool compatibleDrop(Step local,Step before,Step after,int floor);
#endif
bool check1597(M t0,int age,int q,float r,int yaw,float dv,bool loud,int lag=-1,int fl=-65536,int fh=65536){
    auto [x,y,z,s,a,id]=t0;
    assert(ts[id].floor(int(x),int(z))==y);
    Step p{{x-r,x+r},{1e6,-1e6},{z-r,z+r}};
#ifndef PSS_INCOMING1597_LIBRARY
    assert(id==1597);
    assert(int(p.x.l)>=5152&&int(p.x.h)<=5192&&int(p.z.l)>=5272&&int(p.z.h)<=5312);
#else
    assert(id==1597||id==1599);
#endif
    for(int i=int(p.x.l);i<=int(p.x.h);i++)
    for(int j=int(p.z.l);j<=int(p.z.h);j++){
        if(!ts[id].contains(i,j))continue;
        float h=ts[id].floor(i,j);
        p.y=hull(p.y,I(h-79.02f,h+.01f));
    }
    // The contact point may be up to one truncated cell plus 78 below
    // the snapped surface. Undo quarter pushes, then the body checks.
    for(int k=0;k<age;k++){
        // At age >=34 the last 15 movements all use vy=-75.
        // Check that the common suffix already fails before exceeding it.
        assert(age!=34||k<15);
        I vx(1e6,-1e6),vz=vx,v(s-dv-.16f*k,s+dv+2.86f*k);
        // A trajectory must fit both the landing yaw and its launch-facing bin.
        int left=max(a-yaw-512*k,fl-512*(age-k)),right=min(a+yaw+512*k,fh+512*(age-k));
        if(left>right)return false;
        for(int t=left&~15;t<=right;t+=16){
            vx=hull(vx,v*sn(t));vz=hull(vz,v*cs(t));
        }
        for(int j=k?4:q;j>=1;j--){
            if(loud&&((k==0&&j==q-1)||(k==1&&j==4&&q==1))){
                printf(" Last air");p.show();puts("");
                assert(int(p.x.l)>=5130&&int(p.x.h)<=5177);
                assert(int(p.z.l)>=5343&&int(p.z.h)<=5391&&p.y.l>=-339);
            }
            if((k||j!=q)&&!crop1597(p,0))return false;
            if(!undo(p,30,50)||!undo(p,150,50))return false;
            p.x=p.x-vx*.25f+I(-.002f,.002f);p.z=p.z-vz*.25f+I(-.002f,.002f);
            p.y=p.y+min(18.75f,float(age-1-k))+I(-.002f,.002f);
            if(!shrink(p))return false;
        }
        if(!undo(p,30,24)||!undo(p,60,50))return false;
    }
    // Age three has the broadest release assumption. Grant any ground
    // quarter within 130 units on each axis, even motion toward +Z.
    // In the extra timing sweep, on ages 1..7, retain the ordinary
    // movement bound and nonpositive Z before the two ground pushes.
    bool aligned=!loud&&age<=7;
    // The last ground quarter travels with the pre-cap slide vector.
    // Enclose its bearing with extra angular and position rounding slack.
    I wx(1e6,-1e6),wz=wx;
    if(lag>=0){
        float upper=s+dv+age*2.86f,lower=s-dv-age*.16f;
        I speed(lower-.01f,upper+.01f);
        int l=max(a-yaw-age*512,fl),h=min(a+yaw+age*512,fh);
        for(int t=(l-lag-32)&~15;t<=h+lag+32;t+=16){
            wx=hull(wx,speed*sn(t));wz=hull(wz,speed*cs(t));
        }
    }
    auto drop=[&](Step d){
        if(!crop1597(d,100))return false;
#ifdef PSS_INCOMING1597_LIBRARY
        Step after=d;
#endif
        if(!undo(d,60,50)||!undo(d,30,24))return false;
        Step region{d.x+I(-130,130),d.y+I(-1,1),d.z+I(-130,130)};
        if(loud){
            printf(" Required before ground pushes");d.show();puts("");
            assert(d.y.l>=-268);
            assert(int(region.x.l)>=4700&&int(region.x.h)<=5210);
            assert(int(region.z.l)>=5770&&int(region.z.h)<=6400);
            region.y={-10000,10000};
        }
        float high=-1e6;
        int face=0;
        for(int f:supports(region,false)){
            auto &t=ts[f];
            float reach=(s+dv+age*2.86f+1.f)*.25f*t.y+.01f;
            I dx=wx*(t.y*.25f)+I(-.25f,.25f),dz=wz*(t.y*.25f)+I(-.25f,.25f);
            int xl=region.x.l,xh=region.x.h,zl=region.z.l,zh=region.z.h;
            if(lag>=0){
                assert(xl>0&&zl>0);
                xl=max(xl,int(d.x.l-dx.h)-1);xh=min(xh,int(d.x.h-dx.l)+1);
                zl=max(zl,int(d.z.l-dz.h)-1);zh=min(zh,int(d.z.h-dz.l)+1);
            }
            for(int i=xl;i<=xh;i++)
            for(int j=zl;j<=zh;j++){
                if(!t.contains(i,j))continue;
                if(aligned&&(i+1<d.x.l-reach||i>d.x.h+reach||
                             j+1<d.z.l-.01f||j>d.z.h+reach))continue;
                if(lag>=0&&(!(I(i,i+1)+dx).meets(d.x)||!(I(j,j+1)+dz).meets(d.z)))continue;
                if(lag>=0){
                    auto near=[](I b){return max({0.f,b.l,-b.h});};
                    auto far=[](I b){return max(-b.l,b.h);};
                    I u=d.x-I(i,i+1),v=d.z-I(j,j+1);
                    if(hypot(near(u),near(v))>reach||
                       hypot(far(u),far(v))<(s-dv-age*.16f-1.f)*.25f*t.y-.01f)continue;
                }
                float h=t.floor(i,j);
                if(h>high)high=h,face=f;
                if(d.y.l-1<=h&&h<=d.y.h+1){
#ifdef PSS_INCOMING1597_LIBRARY
                    if(lag>=0&&!compatibleDrop({I(i,i+1)+dx,I(h-1,h+1),I(j,j+1)+dz},d,after,f))continue;
#endif
                    if(lag<0){
                        printf(" residual radius%.0f age%d q%d on %d from (%d,%d) to",r,age,q,f,i,j);
                        d.show();puts("");
                    }
                    return true;
                }
            }
        }
        if(loud){
            printf(" Highest support %.6f on %d\n",high,face);
            assert(high<-299);
        }
        return false;
    };
    if(!aligned)return drop(p);
    // Preserve locality between the drop and its candidate support.
    for(double i=p.x.l;i<=p.x.h;i+=8)for(double j=p.z.l;j<=p.z.h;j+=8)
        if(drop({{float(i),min(float(i+8.001),p.x.h)},p.y,
                 {float(j),min(float(j+8.001),p.z.h)}}))return true;
    return false;
}

// Bound the angle change for standard positive, facing-aligned entries.
// Includes update_air_without_turn's optional sideways component.
// This numerical calculation assumes ordinary finite values, no wind,
// positive friction <=1.001 and no intervening reset of either vector.
void standardRelease(){
    double unit=32768/acos(-1.0);
    for(int a=0;a<65536;a++){
        double rad=atan2(double(sn(a)),double(cs(a)));
        assert(abs(remainder(rad*unit-a,65536.))<=16);
        assert(abs(hypot(double(sn(a)),double(cs(a)))-1)<.00001);
    }
    for(int i=0;i<=1024;i++)for(double b:{-.501,.501})
        assert(abs(atan((i+b)/1024.)*unit-gArctanTable[i])<8);
    for(const auto& t:ts)if(t.id&&t.y>.01f)
        assert(10*hypot(double(t.x),double(t.z))<10.01);
    // Given a launch above 298 the pre-friction length exceeds 297,
    // and the pre-slope length exceeds 287. The stick's unnormalized
    // change is k*(z,-x) + (0,-k*k*z), |k| <= .05. Renormalization
    // preserves its angle. Grant additional slack for table rounding.
    assert(309.850006-10-7*.16>298);
    assert(298/1.001-10.02>287);
    double bound=unit*(asin(10.02/287)+asin(.0526)+asin(10.02/297))+16+8+32;
    int maxLag=0;
    for(int d=-ceil(bound);d<=ceil(bound);d++){
        // update_sliding_angle's forward-facing branches.
        int after=d>0?max(0,d-512):min(0,d+512);
        maxLag=max(maxLag,abs(after));
    }
    printf("Standard angle bound %.3f, after facing update <= %d plus table error\n",bound,maxLag);
    assert(maxLag+8<1024);
    // If the release support is also the action-selection floor, test
    // the strict downhill condition for every possible pre-update yaw.
    // A different starting floor is left unrestricted in the search.
    for(int id:{1604,1605,1608,1611}){
        int gap=0;
        for(int a=30208-320-8*512;a<=30208+320+8*512;a++)
            gap=max(gap,abs(int(s16(ts[id].ang-a))));
        printf("Floor %d downhill yaw %d max separation %d\n",id,ts[id].ang,gap);
        assert(gap<16384);
    }
}

bool withFacing(M target,int r,int age,int q,int lag){
    int delta=age*512+r*16;
    for(int u=target.a-delta;u<=target.a+delta;u+=128)
        if(check1597(target,age,q,r,r*16,r*.5f,false,lag,u,u+127))return true;
    return false;
}

#ifndef PSS_INCOMING1597_LIBRARY
int main(){
    setup();indexCeilings();
    M target{5172.88232f,-256.815063f,5292.66064f,309.850006f,30208,1597};
    for(int i:{0,20})for(int q=1;q<=4;q++){
        printf("Trial %d quarter %d\n",i,q);
        bool b=check1597(target,3,q,i,i*16,i*.5f,true);
        assert(!b);
    }
    // For the extra ages 1..7, grant 8192 yaw units between the
    // ground vector and facing in addition to every air turn.
    for(int a=target.a-320-7*512-8192;a<=target.a+320+7*512+8192;a+=16)
        assert(cs(a)<0);
    standardRelease();
    vector<array<int,3>> remaining;
    for(int i:{0,20})for(int age=1;age<=34;age++){
        int mask=0;
        for(int q=1;q<=4;q++)if(check1597(target,age,q,i,i*16,i*.5f,false))mask|=1<<(q-1);
        if(mask)printf("trial %d age %d mask %d\n",i,age,mask);
        for(int q=1;q<=4;q++)if(mask&(1<<(q-1)))remaining.push_back({i,age,q});
    }
    vector<int> open(remaining.size());
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(size_t k=0;k<remaining.size();k++){
        auto [r,age,q]=remaining[k];
        assert(age<=7);
        open[k]=withFacing(target,r,age,q,r?1024:5120);
    }
    for(size_t k=0;k<remaining.size();k++){
        auto [r,age,q]=remaining[k];
        printf("radius%d age%d q%d lag%d open%d\n",r,age,q,r?1024:5120,open[k]);
        assert(!open[k]);
    }
}
#endif
