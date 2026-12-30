// Intersect the two necessary tests at the inner edge of 1597.
// Output one row per retained floor query. Each row is still an
// overestimate. The face and speed bounds need not be jointly attainable.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main lift41_main
#include "lift41.cpp"
#undef main
#pragma GCC diagnostic pop
namespace strip {
const I nil(1e6,-1e6);
int D(int x,int z){return (x-4860)*533+(z-5748)*331;}
struct Prices {
    vector<pair<double,double>> table;
    Prices(){
        for(double w:{.5,.875,1.25,2.,3.,4.,6.,10.,20.}){
            double peak=0;
            for(int t=0;t<65536;t+=16)
                peak=max(peak,1.5*abs(cs(t))+w*abs(sn(t)));
            table.emplace_back(w/512.,peak+1.01*w/512.+.00401);
        }
    }
    I speed(int t){
        int d=max({0,t+23721,-23728-t-15});
        double width=1.51*32;
        for(auto [weight,cost]:table)width=min(width,32*cost-weight*d);
        return {float(292.614+1.35*32-width),float(292.616+1.35*32+width)};
    }
} prices;
bool next(int x,int z,float h,int a,I speed){
    Step body{{float(x),float(x+1)},h,{float(z),float(z+1)}};
    pushBox(body,60,50);pushBox(body,30,24);
    // A second immediate landing would consume the airborne action.
    // Allow independent speed and yaw choices on this next quarter.
    int lo=max(a-513,-23728-513*31),hi=min(a+15+513,-23721+513*31);
    I s=speed+I(-2.86f,.16f);
    for(int b=lo&~15;b<=hi;b+=16){
        Step p=body;
        p.x=p.x+s*sn(b)*.25f;p.z=p.z+s*cs(b)*.25f;
        p.y=p.y+.5f;
        pushBox(p,150,50);pushBox(p,30,50);
        float unused=0;
        if(lift::floorCheck(p,lift::Fly,0,unused))return true;
    }
    return false;
}
void scan(int a,int b,int maxD){
    int cnt=0,total=0,mask=0;
    I X=nil,Z=nil,Y=nil,A=nil,V=nil;
    puts("x,z,y,quarter_mask,min_yaw,max_yaw,min_speed,max_speed,angle_bins");
    // Include every 1597 query, even outside the supported-entry hull.
    int checked=0;
    for(int x=5016;x<5279;x++)for(int z=5424;z<5630;z++){
        auto &t=ts[1597];if(!t.contains(x,z))continue;
        float h=t.floor(x,z),y=h;
        if(h< -299.165466309f||h> -284.806152344f)continue;
        for(int i=0;i<32;i++)for(int k=0;k<4;k++)y+=max(-75.f,2.f-4*i)*.25f;
        if(y< -1919.165771484375f||y> -1904.8060302734375f)continue;
        checked++;
        I yaw=nil,vel=nil;
        int qs=0,bins=0;
        for(int t=a&~15;t<=b;t+=16){
            const I s=prices.speed(t);
            if(s.l>s.h)continue;
            double rate=(533.*sn(t)+331.*cs(t))*.25;
            if(maxD+4*max(0.,rate*s.h+864*.002)<D(x,z))continue;
            for(float l=s.l;l<=s.h;l+=2.f){
                I v(l,min(s.h,l+2.f));
                double delta=max(rate*v.l,rate*v.h)+864*.002;
                int m=0;
                for(int q=1;q<=4;q++)if(D(x,z)<=maxD+q*delta)m|=1<<(q-1);
                if(!m||!next(x,z,h,t,v))continue;
                qs|=m;
                if(yaw.h<t)bins++;
                yaw=hull(yaw,{float(t),float(t+15)});
                vel=hull(vel,v);
            }
        }
        if(!qs)continue;
        printf("%d,%d,%.9f,%d,%.0f,%.0f,%.9f,%.9f,%d\n",x,z,h,qs,yaw.l,yaw.h,vel.l,vel.h,bins);
        cnt++;total+=bins;mask|=qs;X=hull(X,x);Z=hull(Z,z);Y=hull(Y,h);A=hull(A,yaw);V=hull(V,vel);
    }
    assert(checked==21489);
    fprintf(stderr,"%d cells %d cell-bins qmask %d x %.0f %.0f z %.0f %.0f y %.9f %.9f yaw %.0f %.0f speed %.9f %.9f\n",cnt,total,mask,X.l,X.h,Z.l,Z.h,Y.l,Y.h,A.l,A.h,V.l,V.h);
}
}
int main(int argc,char**argv){
    assert(argc==3);setup();
    ifstream entry(argv[1]),post(argv[2]);assert(entry&&post);
    string line;int lo=65536,hi=-65536,maxD=1000000,cnt=0,excluded=0;
    while(getline(entry,line)){
        int d,q,h;
        if(sscanf(line.c_str(),"edge1597 D<=%d q%d yaw<=%d",&d,&q,&h)==3){
            assert(d==863);maxD=d;hi=max(hi,h);cnt++;
        }
        if(line.find(" Q0")!=string::npos)excluded++;
        if(line.rfind("1597 ",0)==0)assert(line.find("x[5016.000,5112.000]")!=string::npos&&line.find("z[5424.000,5549.000]")!=string::npos);
    }
    assert(cnt==4&&excluded==18);
    while(getline(post,line)){
        int a,b;
        if(sscanf(line.c_str(),"bin 1597 1 %d %d",&a,&b)==2)lo=min(lo,a);
    }
    assert(lo==-39376&&hi==-38353);
    strip::scan(lo,hi,maxD);
}
