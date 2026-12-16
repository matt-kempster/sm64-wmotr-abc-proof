// Screen for rail returns after up to four quarters in each of two actions.
// Kinematics only. See README for admissibility and omitted movement checks.
#include "../late-1042/search/motion.h"
const int rail[] = {1016,1020,1021,1024,1025,1028,1029,1032,1033,1023,1036,1039,1040,
                    1171,1172,1173,1174,1175,1176,1177,1178,982,1131};
struct Result{
    long long starts=0, drops[5]={}, lands[5]={}, same=0, close=0;
    float closest=1e9;
    M start{},end{};
    int q=0,r=0;
};
void attempt(M m,Result &out,float change){
    M start=m;
    out.starts++;
    float h;
    for(int q=1;q<=4;q++){
        float scale=ts[m.f].y*(m.s*.25f);
        m.x+=scale*sn(m.a);
        m.z+=scale*cs(m.a);
        wall(m.x,m.y+30,m.z,24,q);
        wall(m.x,m.y+60,m.z,50,q);
        m.f=floorAt(m.x,m.y,m.z,h);
        if(!m.f)return;
        if(m.y<=h+100.f){m.y=h;continue;}
        out.drops[q]++;
        wall(m.x,m.y+60,m.z,50,0);
        wall(m.x,m.y+30,m.z,24,0);
        for(int offset=-896;offset<=896;offset+=128){
            M air=m;
            air.a+=offset;
            air.s+=change;
            for(int r=1;r<=4;r++){
                air.x+=sn(air.a)*(air.s*.25f);
                air.z+=cs(air.a)*(air.s*.25f);
                // Allow passage through intermediate contacts. The real action
                // can stop there (wall bonk or ledge grab).
                wall(air.x,air.y+150,air.z,50,r);
                wall(air.x,air.y+30,air.z,50,r);
                air.f=floorAt(air.x,air.y,air.z,h);
                if(!air.f)break;
                if(air.y>h+.001f)continue;
                out.lands[r]++;
                if(start.f==air.f)out.same++;
                float err=hypotf(start.x-air.x,start.z-air.z);
                if(err<3)out.close++;
                if(err<out.closest){
                    out.closest=err;out.start=start;out.end=air;out.q=q;out.r=r;
                }
                break;
            }
        }
        return;
    }
}
int main(int argc,char**argv){
    if(argc!=4||atoi(argv[1])<=0||atoi(argv[2])<=0)return 1;
    init();
    int stride=atoi(argv[2]);
    float speed=atof(argv[1]);
    bool forward=atoi(argv[3])!=0;
    #pragma omp parallel for schedule(dynamic)
    for(int id:rail){
        const Tri &t=ts[id];
        Result out;
        set<pair<int,int>> pts;
        for(int e=0;e<3;e++){
            Pt u=t.v[e],v=t.v[(e+1)%3];
            int len=max(abs(v.x-u.x),abs(v.z-u.z));
            for(int i=0;i<=len;i++){
                int x=lround(u.x+double(i)*(v.x-u.x)/len),z=lround(u.z+double(i)*(v.z-u.z)/len);
                for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++)
                    if(t.contains(x+j,z+k))pts.emplace(x+j,z+k);
            }
        }
        for(auto [x,z]:pts)for(float dx:{0.f,.98f})for(float dz:{0.f,.98f}){
            float X=x+copysignf(dx,x),Z=z+copysignf(dz,z),Y=t.floor(x,z),h;
            wall(X,Y+60,Z,50,0);
            wall(X,Y+30,Z,24,0);
            if(floorAt(X,Y,Z,h)!=id||fabsf(Y-h)>.01f)continue;
            for(int a=-32768;a<32768;a+=stride){
                if(!forward && t.x*sn(a)+t.z*cs(a)<.065f)continue;
                attempt({X,Y,Z,speed,a,id},out,forward?.15f:-.85f);
            }
        }
        #pragma omp critical
        {
            printf("%d %lld",id,out.starts);
            for(int i=1;i<=4;i++)printf(" %lld",out.drops[i]);
            for(int i=1;i<=4;i++)printf(" %lld",out.lands[i]);
            printf(" %lld %lld",out.same,out.close);
            if(out.closest<1e9){
                printf(" %.6f %d %d",out.closest,out.q,out.r);
                out.start.print();out.end.print();
            }
            puts("");fflush(stdout);
        }
    }
}
