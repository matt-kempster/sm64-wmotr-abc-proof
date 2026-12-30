// Backsolve starting yaw for turn-then-brake patterns off the western rim.
// Ideal relative stick angles, static geometry, waiting star, no award.
#define PSS_PICKUP_RETURN_LIBRARY
#include "pickup_return.cpp"

struct Line {
    Air start;
    int begin,len,angle,pre,post=0;
    int stick(int j) const {
        return j<begin?pre:j<begin+len?angle:j<29?32768:j<29+post?16384:0;
    }
};
int main(){
    init(); indexCeilings();
    long long tested=0, gate=0, landed=0, near=0, hits=0, both=0,straight=0;
    float best=1e9f;
    float nearest=1e9f,maxZ=-1e9f;
    Line miss{};
    Line line{};
    for(int z=-3251;z<=-2985;z+=12){
        int x=ceil(-4895-(z+3251)*153./266);
        float h; int f=floorAt(x,-3050,z,h);
        if(f!=1393&&f!=1394&&f!=1391) continue;
        for(int a=16384;a<=28672;a+=1024)
        for(int n=10;n<=27;n++)
        for(int begin=0;begin<=min(6,29-n);begin++)
        for(int pre:{0,32768}){
            if(pre==0&&begin==0)continue;
            int yaw=0;
            for(int j=0;j<n;j++)yaw=int(yaw-512.f*sn(a));
            if(yaw>-5400||yaw<-12000)continue;
            // Solve for speed at launch to aim at a range of final speeds.
            float loss=29*1.35f-1.5f*(begin*cs(pre)+n*cs(a)-(29-n-begin));
            for(int speed=188;speed<=227;speed++){
                Line l={{{float(x),h,float(z),speed+loss,yaw,f}},begin,n,a,pre};
                auto air=l.start;
                tested++;
                int r=1;
                for(int j=0;j<29&&r==1;j++){
                    r=air.test(l.stick(j));
                    if(j==10&&air.m.x<-5845&&air.m.z>-1778&&r==1)gate++;
                }
                if(r!=2||air.m.f!=1585||air.vy!=37.5f||air.t!=29)continue;
                landed++;
                auto b=air.m;
                bool ok=b.x>=-6425&&b.x<=-6345&&b.z>=2920&&b.z<=2980&&
                    b.y>=-4484&&b.y<=-4477&&b.s>=197&&b.s<=201&&abs(b.a)<=64;
                near+=ok;
                auto saved=air;
                for(l.post=0;l.post<=6;l.post++){
                  air=saved;
                  for(int j=0;j<22;j++){
                    if(air.test(l.stick(j+29))!=1)break;
                    if(air.m.y>=-4325&&!l.post){
                        float r=hypotf(air.m.x+6385,air.m.z-5770);
                        if(r<nearest){nearest=r;miss=l;}
                        maxZ=max(maxZ,air.m.z);
                    }
                    if(!revisit::insideStar(air.m)) continue;
                    hits++;both+=ok;straight+=!l.post;
                    float cost=(ok?0.f:10000.f)+hypotf(air.m.x+6385,air.m.z-5770)+max(0.f,-4315.f-air.m.y);
                    if(cost<best){best=cost;line=l;}
                    break;
                  }
                }
            }
        }
    }
    fprintf(stderr,"lines %lld in opening at 11 %lld landed %lld interior %lld hits %lld both %lld\n",
            tested,gate,landed,near,hits,both);
    fprintf(stderr,"straight %lld nearest %.5f maxZ %.5f\n",straight,nearest,maxZ);
    if(!hits)line=miss;
    if(!landed)return 0;
    auto air=line.start;
    puts("movement,relativeStick,x,y,z,speed,yaw,vy,floor,bounced,contact");
    for(int j=-1;j<51;j++){
        if(j>=0&&air.test(line.stick(j))<1)break;
        printf("%d,%d,%.9f,%.9f,%.9f,%.9f,%d,%.3f,%d,%d,%d\n",j+1,j<0?0:line.stick(j),
              air.m.x,air.m.y,air.m.z,air.m.s,air.m.a,air.vy,air.m.f,air.bounce!=0,revisit::insideStar(air.m));
        if(revisit::insideStar(air.m))break;
    }
}
