// What if the stored +26 rollout speed were already available?
// Include every static floor cell in the finish room. No emulator.
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

struct Axis {
    int lo,hi;
    // Closed overestimate of a signed-truncation cell in this room.
    int distance(int center)const{return max({0,lo-center,center-hi});}
};
constexpr int X=-6385,Z=5770;
const float deck=-4484;
struct Region{
    set<float> heights;
    int nearest=INT_MAX;
    int ex=0,ez=0;
    int rows=0,low=0,platform=0;
    float roof=20000;
    void check(){
        // All possible XZ truncated queries in the closed room rectangle.
        for(int x=-7586;x<=-5128;x++)for(int z=4118;z<=6525;z++){
            rows++;
            float h;
            int f=floorAt(x,deck,z,h);
            assert(live(f)&&h<=deck&&h>=-4587.01f);
            for(auto t:grid[box(x,z)].f){
                if(live(t->id)&&t->contains(x,z)){
                    float ht=t->floor(x,z);
                    if(ht>deck+128+79)continue; // e.g. exterior roof at -2027
                    assert(ht<=deck&&ht>=-4587.01f);
                    heights.insert(ht);
                }
            }
            roof=min(roof,ceiling(x,z,h));
            bool top=(x>=-6741&&x<=-5973&&z>=5321&&z<=6089);
            assert((h==deck)==top);
            if(h==deck)platform++;
            if(deck>h+100){
                low++;
                int dx=Axis{x-1,x}.distance(X),dz=Axis{z,z+1}.distance(Z);
                int d=dx*dx+dz*dz;
                if(d<nearest)nearest=d,ex=x,ez=z;
            }
        }
        printf("room %d platform %d lower %d roof %.8f nearest %.8f at %d %d\n",
               rows,platform,low,roof,sqrt(double(nearest)),ex,ez);
        printf("floor levels");for(float h:heights)printf(" %.9g",h);puts("");
        // Within 10 of an edge plus 200 units in any direction, with
        // extra room for XZ truncation. No high wall or ceiling.
        for(auto &t:ts)if(t.id&&abs(t.y)<=.01f&&t.high>=deck+30){
            int x0=8192,x1=-8192,z0=8192,z1=-8192;
            for(auto v:t.v){x0=min(x0,v.x);x1=max(x1,v.x);z0=min(z0,v.z);z1=max(z1,v.z);}
            assert(x0>-5750+100||x1< -6960-100||z0>6310+100||z1<5100-100);
        }
        assert(roof>deck+128+160&&nearest>=319*319);
    }
};
// Vertical ledger. Grant any selected floor during a quarter, ignore
// horizontal feasibility and allow a full bounce even after wall contact.
// After Mario goes below every live floor's selection threshold he cannot
// recover a room floor on this descent. No intervening aerial action.
void bounce(const Region&r, const char *name,int launch,int gravity){
    float apex=-1e6f,best=-1e6f,bh=0,bv=0;
    int bi=0,bq=0;
    for(float origin:r.heights){
        float y=origin,v=launch;
        for(int i=1;y>=-4667;i++){
            assert(i<30);
            float after=max(-75.f,v-gravity);
            for(int q=1;q<=4;q++){
                y+=v*.25f;
                apex=max(apex,y);
                if(after>=0)continue;
                for(float h:r.heights){
                    if(y>h||int(y)<h-78.f)continue;
                    float top=h;
                    for(float w=-.5f*after;w>0;w-=gravity)top+=w;
                    if(top>best)best=top,bi=i,bq=q,bh=h,bv=-.5f*after;
                }
            }
            v=after;
        }
    }
    printf("%s first arc %.6f bounce %.6f (i%d q%d floor %.6f vy %.3f)\n",
            name,apex,best,bi,bq,bh,bv);
    assert(max(apex,best)< -4424);
}
// Angular support bound. Each of n independent controls has normalized
// components whose squared length is <=1.0001. Given axis cosine u>=0,
// weight k couples forward accumulation and current lateral speed.
// The tangent of sqrt at the indicated positive point majorizes it.
double support(int n,double base,double gain,double point){
    double lin=0,flat=0;
    for(int k=1;k<=n;k++){
        double m=gain*gain*k*k-100;
        double at=sqrt(100+m*point*point);
        flat+=(at+100/at)*.5;lin+=m/(2*at);
    }
    flat*=1.0001;lin*=1.0001;
    double u=lin<0?clamp(-base/(2*lin),0.,1.):1.;
    double upper=max({flat,flat+base+lin,flat+base*u+lin*u*u});
    // Trig basis length and an extra 0.25 for binary32 arithmetic.
    return upper*1.0001+.25;
}
// Ordinary fixed-facing freefall. Grant every normalized analog vector,
// including those that do not come from a raw stick. Compare a loose
// Cauchy estimate and a weighted tangent bound for each eligible length.
void punch(const Region&r){
    for(int a=0;a<65536;a+=16){
        double c=cs(a),s=sn(a);
        assert(c*c+s*s<=1.0001&&sn(a+16384)==c&&cs(a+16384)==-s);
    }
    double y=deck,vy=26;
    int last=0;
    for(int n=1;n<=14;n++){
        y+=vy;vy-=4;
        if(y< -4424)continue;
        last=n;
        // Dot the total displacement with a unit direction (u,v),
        // u>=0. For each input k, its contribution is bounded by
        // sqrt((1.5*k*u)^2 + 100*(1-u*u)) times the stick norm.
        // Tangent at u=.99 is an upper bound as a function of u^2.
        double upper=support(n,10*n-.35*n*(n+1)/2,1.5,.99);
        printf("punch %d Y %.1f displacement <= %.6f gap > %.6f\n",
               n,y,upper,sqrt(double(r.nearest))-117-upper);
        assert(upper<190);
    }
    assert(last==11);
}
// Once an outward-facing heading takes Mario over an edge, only
// reversed forward speed or sideways steering contributes inward.
// Negative part of v_i <= .36 + 1.151*sum_j<=i |c_j| by the 0.35 drag.
// This bound assumes no corrections even in the longer arc below.
void outward(){
    for(int n:{11,13,17,18}){
        double best=1e6;
        for(int j=0;j<=1000;j++)
            best=min(best,support(n,.36*n,1.151,j/1000.));
        printf("outward %d inward <= %.6f required launch vy %.6f\n",
               n,best,2.*(n-1)+60./n);
        if(n<=17)assert(best<187);
    }
}
// A death-plane reading could clear the slide timer with a small
// physical drop. Check every truncated query in a closed outer box
// covering the entire low ground-pound target, including its corners.
void timerFloor(){
    long long count=0;
    set<int> surfaces;
    for(int x=-6502;x<=-6268;x++)for(int z=5653;z<=5887;z++)
    for(int y=-4424;y<=-4370;y++){
        float h;
        int t=floorAt(x,y,z,h);
        assert(live(t)&&h==deck&&y-h<=114);
        surfaces.insert(t);
        count++;
    }
    printf("target %lld queries, static floor %.0f, supports",count,deck);
    for(int t:surfaces)printf(" %d",t);
    puts("");
    // Count the fresh 30 updates after the first slide-kick bounce.
    // Ignore descent on the impact quarter and permit a +79 snap.
    int y=0,vy=12,high=INT_MIN;
    for(int i=1;i<=100;i++){
        int next=max(-75,vy-2);
        if(next<0){
            int twice=2*(y+79),v=-next;
            for(int j=1;j<=30;j++){twice+=v;v=max(-150,v-4);}
            assert(v<0);high=max(high,twice);
        }
        y+=vy;vy=next;
    }
    assert(high== -958);
    printf("best slide kick at timer check %.1f\n",high*.5);
}
int main(){
    init();indexCeilings();
    Region r;r.check();
    bounce(r,"slide",0,4);bounce(r,"slide-kick",12,2);
    punch(r);outward();timerFloor();
}
