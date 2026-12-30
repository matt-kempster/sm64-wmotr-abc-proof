// Try to generate, rather than supply, the second-visit rebound.
// Supply launch on the edge, no box, tangible star, ideal relative stick.
// A geometric star overlap does not execute object interaction code.
#define PSS_PICKUP_RETURN_LIBRARY
#include "pickup_return.cpp"

int main(){
    init(); indexCeilings();
    long long count=0, landed=0, aligned=0, contact=0, both=0;
    float cost=1e9f;
    map<pair<int,int>,int> stopped;
    int longest=0;
    struct Path { Air start; int n,d,b; } best{};
    for(int x=-4895;x<=-4588;x+=4)for(int z=-2759;z<=-2719;z+=10){
        float h; int f=floorAt(x,-3050,z,h);
        if(f!=1393&&f!=1395) continue;
        for(int turns=4;turns<=10;turns++)
        for(int begin=0;begin+turns<=29;begin++)
        for(int speed=390;speed<=460;speed++){
            Air a{{float(x),h,float(z),speed*.5f,-turns*512,f}};
            auto start=a;
            count++;
            int result=1;
            for(int n=0;n<29&&result==1;n++)
                result=a.test(n>=begin&&n<begin+turns ? 16384:0);
            stopped[{result,a.m.f}]++;
            if(a.t>longest){
                longest=a.t;
                fprintf(stderr,"n %d result %d f %d xyz %.2f %.2f %.2f\n",a.t,result,a.m.f,a.m.x,a.m.y,a.m.z);
            }
            if(result!=2||a.m.f!=1585||a.vy!=37.5f||a.t!=29)continue;
            landed++;
            auto b=a.m;
            bool ok=b.x>=-6425&&b.x<=-6345&&b.z>=2920&&b.z<=2980&&
                b.y>=-4484&&b.y<=-4477&&b.s>=197&&b.s<=201&&abs(b.a)<=64;
            aligned+=ok;
            for(int j=0;j<14;j++){
                if(a.test(0)!=1)break;
                if(!revisit::insideStar(a.m)) continue;
                contact++;both+=ok;
                float score=(ok?0:10000)+hypotf(a.m.x+6385,a.m.z-5770);
                if(score<cost){cost=score;best={start,turns,begin,j+1};}
                break;
            }
        }
    }
    fprintf(stderr,"tried %lld landed %lld grid %lld contact %lld both %lld\n",count,landed,aligned,contact,both);
    for(auto [k,v]:stopped)if(v>1000)fprintf(stderr,"%d %d %d\n",k.first,k.second,v);
    if(!contact)return 0;
    Air a=best.start;
    puts("movement,relativeStick,x,y,z,speed,yaw,vy,floor,bounced,contact");
    for(int n=0;n<=29+best.b;n++){
        int input=(n>best.d&&n<=best.d+best.n)?16384:0;
        if(n)a.test(input);
        printf("%d,%d,%.9f,%.9f,%.9f,%.9f,%d,%.3f,%d,%d,%d\n",
          n,input,a.m.x,a.m.y,a.m.z,a.m.s,a.m.a,a.vy,a.m.f,a.bounce!=0,revisit::insideStar(a.m));
    }
}
