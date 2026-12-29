// Static, supplied freefall geometry. No automatic switch into braking is assumed.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

constexpr int face=-24368;
constexpr float terminal=301.6285400390625f;
constexpr int neutral=-1;
struct Delta {
    float x,z;
};
float airSpeed(float v,int d){
    v-=.35f;
    if(d!=neutral)v+=cs(d)*1.5f;
    return v-1;
}
Delta travel(float v,int d){
    float b=d==neutral ? 0.f : sn(d)*10;
    return {(v*sn(face)+b*sn(face+16384))*.25f,
            (v*cs(face)+b*cs(face+16384))*.25f};
}

// Reject a ceiling if even a single eligible static triangle could obstruct
// the air step. No reliance on first-match ordering among ceilings.
vector<Tri*> ceilings;
bool clearHeight(float x,float y,float z,float floor){
    int i=x,j=z,h=floor+80;
    for(auto t:ceilings){
        bool inside=true;
        for(int k=0;k<3;k++)if(t->k[k]+t->dz[k]*i-t->dx[k]*j>0)inside=false;
        if(!inside)continue;
        float top=t->floor(i,j);
        if(h>top+78.f)continue;
        if(y<=floor ? top-floor<=160 : y+160>top)return false;
    }
    return true;
}

// Stop at the first contact. Positions reaching a wall before touchdown
// are outside this model, so no wall, ledge or bonk behavior is inferred.
int flight(M& m,float vy,int d,int limit,bool verbose=false,int lastD=-2){
    int q=0;
    while(q<limit){
        if(wall(m.x,m.y+60,m.z,50,0)||wall(m.x,m.y+30,m.z,24,0))return -1;
        float g;
        m.f=floorAt(m.x,m.y,m.z,g);
        if(!m.f||!clearHeight(m.x,m.y,m.z,g)||m.y<=g)return -2;
        if(verbose){printf(" start %d",q);m.print();printf(" vy %.9g Ygap %.9g\n",vy,m.y-g);}
        if(lastD!=-2&&q+4>=limit)d=lastD;
        m.s=airSpeed(m.s,d);
        Delta a=travel(m.s,d);
        for(int k=1;k<=4&&q<limit;k++){
            q++;
            m.x+=a.x;m.y+=vy*.25f;m.z+=a.z;
            if(wall(m.x,m.y+150,m.z,50,k)||wall(m.x,m.y+30,m.z,50,k))return -3;
            m.f=floorAt(m.x,m.y,m.z,g);
            if(!m.f||!clearHeight(m.x,m.y,m.z,g))return -4;
            if(m.y<=g){
                if(verbose)printf(" touchdown q%d intended Y %.12g\n",q,m.y);
                m.y=g;return q;
            }
        }
        vy=max(-75.f,vy-4);
    }
    return 0;
}


// One inverse representative per bin, with independent validation by
// forward replay. Float32 additions can round differently when retraced.
M backwards(M target,int d,int n){
    while(n>0){
        Delta a=travel(target.s,d);
        int j=1+(n-1)%4;
        for(int k=0;k<j;k++){target.x-=a.x;target.z-=a.z;}
        target.s+=1;
        if(d!=neutral)target.s-=cs(d)*1.5f;
        target.s+=.35f;
        n-=j;
    }
    return target;
}
M goal(){return {1460,ts[1220].floor(1460,-2782),-2782,terminal,face,1220};}
bool same(M a,M b){
    return tie(a.x,a.y,a.z,a.s,a.a,a.f)==tie(b.x,b.y,b.z,b.s,b.a,b.f);
}

int fan(M target,int q,float vy){
    float y=target.y;
    for(int i=q-1;i>=0;i--)y-=max(-75.f,vy-4*(i/4))*.25f;
    int exact=0,road=0,landed=0;
    int angle=-2;
    float minEast=1e5f;
    M best{};
    for(int j=-1;j<4096;j++) {
        int d=j==-1?neutral:j*16;
        M a=backwards(target,d,q);
        a.y=y;
        M m=a;
        float h;
        a.f=floorAt(m.x,m.y,m.z,h);
        if(!deck(a.f)||m.y<=h)continue;
        road++;
        int n=flight(m,vy,d,q);
        if(n!=q)continue;
        landed++;
        if(!same(m,target))continue;
        exact++;
        if(a.x<minEast){minEast=a.x;best=a;angle=d;}
    }
    if(q==13 || (vy==-16 && q>13)){
        printf("goal %.6f q%d vy %.0f clear start %d on time %d exact %d",target.x,q,vy,road,landed,exact);
        if(exact){
            float h=0;
            int f=floorAt(best.x,best.y,best.z,h);
            assert(f==best.f&&deck(f));
            printf(" least X d %d",s16(angle));best.print();
            printf(" starting gap %.9g",best.y-h);
        }
        puts("");
    }
    return exact;
}

// A direct way to test if the old freefall heading can be reused.
// The air inputs are ideal constant relative directions, not raw pads.
void oldPose(M old,M target){
    float least=1.e9f;
    int landed=0,angle=0;
    M best{};
    for(int i=-1;i<4096;i++){
        int d=i==-1?neutral:i*16;
        M a=old;
        if(flight(a,-20,d,16)<=0)continue;
        landed++;
        float gap=hypotf(a.x-target.x,a.z-target.z);
        if(gap<least){least=gap;best=a;angle=d;}
    }
    printf("original pose %d landings, nearest XZ %.9g d %d",landed,least,s16(angle));
    best.print();puts("");
}


int main(){
    init();
    for(auto& t:ts)if(t.id&&t.y<-.01f)ceilings.push_back(&t);
    M m{2172.696533203125f,-1863,-2097.17578125f,307.028564453125f,face,0};
    float low=0,high=0;
    int eligible=0;
    for(int iy=-1876*8192;iy<=-1850*8192;iy++){
        M a=m;
        a.y=float(iy)/8192;
        if(flight(a,-20,neutral,13)!=13||!same(a,goal()))continue;
        if(!eligible)low=float(iy)/8192;
        high=float(iy)/8192;
        eligible++;
    }
    printf("neutral heights %.12g..%.12g count %d\n",low,high,eligible);
    assert(eligible>0&&int((high-low)*8192)+1==eligible);
    int n=flight(m,-20,neutral,13,true);
    printf("neutral %d",n);m.print();puts("");
    M known{2199.198797066551f,-1863,-2095.07897776927f,306.58091f,face,0};
    oldPose(known,goal());
    int q=flight(known,-20,0,13,true);
    printf("full forward ideal %d",q);known.print();puts("");

    M b=goal();
    assert(n==13&&same(m,b));
    int contacts=0;
    for(int i=0;i<43;i++){Pin p;int r=update(m,p);assert(r==0);contacts+=p.pairs;}
    printf("conditional brake pairs %d",contacts);m.print();puts("");
    M alt{1479.9798583984375f,ts[1541].floor(1479,-2786),-2786.167724609375f,307.054718017578125f,face,1541};
    assert(contacts==172 && same(m,alt));
    for(int vy:{-12,-16,-20}){
        int total=0;
        for(int i=1;i<=16;i++){
            int hits=fan(b,i,vy);
            if(vy==-16 && i==13)assert(hits==635);
            if(vy==-16 && i<13)assert(!hits);
            total+=hits;
        }
        printf("vy %d total exact matches %d\n",vy,total);
    }
    int direct=fan(m,13,-20);
    assert(direct==1903);
    int fixed=fan(alt,14,-16);
    assert(fixed==203);
    M e=backwards(alt,1200,14);e.y=alt.y+74;
    int num=flight(e,-16,1200,14,true);
    printf("direct %d",num);e.print();puts("");
    assert(num==14&&same(e,alt));
    M approx{1480.003f,m.y,-2786.195f,307.180878f,face,1541};
    fan(approx,13,-20);
    M launch=goal();
    launch.x=1464;launch.z=-2786;launch.y=ts[1220].floor(1464,-2786);
    printf("nearby aim");launch.print();puts("");
    for(int shift:{0,4}){
        M t{2174.4287109375f+shift,-1863,-2098.978515625f-shift,307.028564453125f,face,0};
        int r=flight(t,-20,neutral,13,true,16384);
        printf("final sideways %d",r);t.print();puts("");
        assert(r==13&&same(t,shift?launch:goal()));
    }
    for(int j:{1,13}){
        M t=backwards(launch,16384,j);
        for(int v:{-16,-20,-24,-32}){
            t.y=launch.y;for(int k=j-1;k>=0;k--)t.y-=float(v-4*(k/4))*.25f;
            M a=t;
            if(flight(a,v,16384,j)==j&&same(a,launch)){
                printf("nearby q%d vy %d",j,v);t.print();puts("");
                break;
            }
        }
    }
    // The two-direction search in pin_air_tail.cpp found this landing.
    M small=goal();
    small.x=1462.25f;small.z=-2784.9375f;
    small.y=ts[1220].floor(1462,-2784);
    M inverse=backwards(backwards(small,5056,1),neutral,12);
    inverse.y=-1863;
    printf("two directions start %.15g %.15g %.15g %.15g\n",inverse.x,inverse.y,inverse.z,inverse.s);
    int reached=flight(inverse,-20,neutral,13,true,5056);
    printf("two directions %d",reached);inverse.print();puts("");
    int near=fan(approx,14,-16);
    assert(near==193);

}
