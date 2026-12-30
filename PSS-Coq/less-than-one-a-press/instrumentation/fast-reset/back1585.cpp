// Work backward from the low ground-pound disk.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main near_bounce_entry
#include "near_bounce.cpp"
#undef main
#pragma GCC diagnostic pop
#if defined(NDEBUG) || defined(__FAST_MATH__)
#error "Use ordinary floating point and enable assertions"
#endif

// Positive Z effects in each static query. Every face tests the original
// coordinates. Ignore negative effects. Grant all positive faces in the
// mesh once each. Even mayHit's wider Y range is safe for these faces.
void bands(){
    vector<const Tri*> w;
    for(auto &t:ts)if(t.id&&fabsf(t.y)<=.01f&&t.low<=-3500&&t.z>0)w.push_back(&t);
    int left=-9999,lo=9999,hi=-9999,right=9999;set<int> seen;
    for(int x=-8192;x<8192;x+=32)for(int z=-8192;z<8192;z+=4){
        int gain=0;
        for(auto t:w)if(near_bounce::mayHit(*t,{float(x),float(x+32)},{float(z),float(z+4)})){
            int dz=ceil(100.*t->z+.01);
            if(t->x==0&&t->y==0&&t->z==1&&t->o==-4118)dz=min(dz,max(0,4169-z));
            gain+=dz;
            if(z>0&&z<5400)seen.insert(t->id);
        }
        if(!gain)continue;
        if(z<0)left=max(left,z+4+gain);
        else if(z<5400)lo=min(lo,z),hi=max(hi,z+4+gain);
        else right=min(right,z);
    }
    fprintf(stderr,"left %d through [%d %d] right %d faces",left,lo,hi,right);
    for(int i:seen)fprintf(stderr," %d",i);
    fputc(10,stderr);
    assert(left<=-1689&&lo>=4060&&hi<=4416&&right>=5900);
}

#include "back1585.h"
void directions(){
    double prev=1e5,prevC=2;
    for(int i=0;i<=32768;i+=16){
        double c=cs(i),a=sn(i);
        assert(cs(-i)==c && fabs(sn(-i))==fabs(a) && c*c+a*a<=1.000001);
        double upper=max(0.,c)*135+10*fabs(a);
        if(i>1024)assert(upper<=prev);
        assert(c<=prevC);
        prev=upper;prevC=c;
    }
}

// Outer candidate boxes. Floor 1585 depends on the integer Z alone.
// Count accepted movements AFTER the first rebound. Switchover happens
// on movement k+1. The full 500 gap is tested before that movement.
struct Row1585 { int z,xhi; float y; double plane; unsigned mask; int last; };
vector<Row1585> floorRows;
void mesh(){
    auto &t=ts[1585]; assert(t.x==0);
    for(int z=-1778;z<=3047;z++){
        int x=-5845;while(!t.contains(x,z)&&x>=-6869)x--;
        assert(x>=-6869&&t.contains(-6869,z));
        double plane=-4034.-456.*(z+1778)/4825;
        float y=t.floor(x,z);assert(fabs(y-plane)<.002);
        Row1585 r{z,x,y,plane,0,-1};
        float h=y,v=37.5f;
        for(int n=1;n<=29;n++){
            for(int q=0;q<4;q++)h+=v*.25f;
            v=max(-75.f,v-4.f);
            assert(fabs(h-(plane+39.5*n-2*n*n))<.5);
            if(h>=-4424)r.last=n;
            if(h>=-4424&&h< -4370)r.mask|=1u<<n;
        }
        assert(h< -4424&&v<0);
        floorRows.push_back(r);
    }
}
double rise(int k){return 39.5*k-2*k*k;}
struct Bounds1585{
    // a is a LOWER bound on absolute facing, s an UPPER speed limit.
    double before[30]={},after[30][30]={};
    Bounds1585(double s,int a){
        assert(s>=135 && s<=400);
        for(int k=0;k<=29;k++){
            int d=max(0,a-513*k-15)&~15;
            if(k)before[k]=before[k-1]+(s+.16*k)*max(0.f,cs(d))+.02;
            after[k][k]=before[k];
            for(int j=k+1;j<=29;j++){
                double v=s+.16*j;
                // Freeze the facing in freefall. As in back1585.h, the
                // side term and the forward term are perpendicular.
                double dx=d>=1024?v*max(0.f,cs(d))+10.*fabs(sn(d)):sqrt((v*v+100)*1.000001);
                after[k][j]=after[k][j-1]+dx+.02;
            }
        }
    }
    bool keep(Row1585 r,int k,int n,bool walls,double target)const{
        if(k>=n || !(r.mask&(1u<<n)))return false;
        // The clipped projection charges each static interval at most
        // once, even if Mario moves backwards and returns. Two units
        // cover truncation at both end points of the projected drop.
        double early=walls?max(0,-1689-r.z):0;
        // For increasing Z truncation changes the difference by at most
        // one unit. For a decreasing Z the positive allowance is trivial.
        double dz=min(4060.-r.z,early+before[k]+1.01);
        double drop=min(r.plane+4587,456./4825*dz+1.5);
        if(rise(k)+drop+2<=500)return false;
        double zhi=r.z+(r.z>=0);
        return max(zhi,walls?-1689.:-8192.)+after[k][n]+(walls?356:0)>=target;
    }
};

void boxes(double s,int a,bool pushes,double target){
    Bounds1585 b(s,a);
    for(int n=1;n<=29;n++)for(int k=0;k<n;k++){
        int begin=0,count=0;
        for(auto r:floorRows){
            if(b.keep(r,k,n,pushes,target)){
                if(r.z>=-1689 && s<=251){
                    assert(n>=23 && n<=26 && k>=15 && k<=17);
                    assert(s>247.5 && (a<4150 || s>250.125));
                }
                if(!count)begin=r.z;
                count++;
            }else if(count){
                auto &f=floorRows[begin+1778],&l=floorRows[begin+1778+count-1];
                printf("%.3f,%d,%s,%s,%d,%d,-6870,%d,%.9g,%.9g,%d,%d,%d\n",s,a,
                    pushes?"walls":"plain",target<5680?"disk":"inner",k,n,l.xhi,
                    l.y,f.y,f.z-(f.z<=0),l.z+(l.z>=0),count);
                count=0;
            }
        }
        assert(!count);
    }
}
void checkCohort(const char* name){
    ifstream in(name);string row;assert(getline(in,row));
    int count=0,survive=0; double high=-1e8;
    while(getline(in,row)){
        replace(row.begin(),row.end(),',',' ');
        istringstream ss(row);float f;for(int i=0;i<14;i++)assert(ss>>f);
        float y,z,s;int a,n;assert(ss>>y>>z>>s>>a>>n);
        auto r=floorRows[int(z)+1778];
        assert(r.y==y && r.last==n);
        high=max(high,back1585_cap(z,s,a,n));
        Bounds1585 b(s,abs(a));
        for(int j=1;j<=n;j++)for(int k=0;k<j;k++)if(b.keep(r,k,j,true,5653))survive++;
        count++;
    }
    fprintf(stderr,"tested %d, max Z %.3f, passing timer and disk %d\n",count,ceil(1000*high)/1000,survive);
    assert(count && !survive && high<5653);
}
#ifndef PSS_BACK1585_LIBRARY
int main(int argc,char **argv){
    init();directions();bands();mesh();
    // Positive control. This is the 1585 bounce in the archived JP
    // pickup from a supplied 1601 rebound, updates 40, 56 and 65.
    auto r=floorRows[-497+1778];
    assert(r.y==-4155.064453125f && r.xhi>=-6819);
    assert(Bounds1585(259.4929504394531,4384).keep(r,16,25,false,5687.2685546875));
    for(int i=1;i<argc;i++)checkCohort(argv[i]);
    puts("speed_max,abs_yaw_min,wall_model,target,complete_before_freefall,complete_before_Z,x_low,x_high,y_low,y_high,z_low,z_high,z_queries");
    for(double s:{247.5,250.125,251.,255.,259.5,265.,280.,300.})
      for(int a:{0,3000,4000,4150,4300,4384,4600,5000,6000,7000,7700})
        for(bool pushes:{false,true})
          for(double target:{5653.,5687.2685546875})boxes(s,a,pushes,target);
}
#endif
