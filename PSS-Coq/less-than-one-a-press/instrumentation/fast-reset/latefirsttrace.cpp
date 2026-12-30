// Trace the actual body queries before each movement of a supplied launch.
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"

#include "latefirstbounds.h"
void sweep(Entry p,I &X,I &Z,I &S,int &A,int &B){
    auto [x,y,z,v,b,f]=p.input;
    assert(f==1175&&p.prior.size==0&&v>=288);
    auto &t=ts[f];
    for(int d=0;d<65536;d+=16){
        for(int j=0;j<64;j++){
            auto [u,w]=bounds(p.input,I(j/64.f,(j+1)/64.f),d,d+16);
            // The vector has |X| < -Z, so its yaw lies within
            // 8192 of 32768. The turn toward the slide is at most 512.
            assert(max(-u.l,u.h)< -w.h && abs(int(s16(b-32768)))<8192);
            X=hull(X,I(x)+u*.25f*t.y);
            Z=hull(Z,I(z)+w*.25f*t.y);
            S=hull(S,length2(u,w));
        }
    }
    A=b-512; B=b+512;
}
void drop(Step &r){
    pushBox(r,30,24);pushBox(r,60,50);
    for(int x=int(r.x.l);x<=int(r.x.h);x++)
    for(int z=int(r.z.l);z<=int(r.z.h);z++){
        float h;
        int f=floorAt(x,r.y.l,z,h);
        assert(f==1653&&r.y.l>h+100.f&&r.y.h+160.f<ceiling(x,z,h));
    }
}
void envelope(Entry p) {
    I X(1e6,-1e6),Z=X,S=X;
    int A=65536,B=-65536;
    int count=0;
    for(float mag:{0.f,.25f,.5f,.75f,1.f})
    for(int d=0;d<65536;d+=16){
        Exit e{};Contacts c{};
        auto v=slide303(p.input,d,mag);
        assert(roll(p,v,c,e));
        assert(e.q==1&&c.size==0&&e.end.f==1653);
        count++;
        X=hull(X,e.end.x); Z=hull(Z,e.end.z); S=hull(S,e.end.s);
        A=min(A,int(uint16_t(e.end.a)));B=max(B,int(uint16_t(e.end.a)));
    }
    printf("released %d X[%.9g,%.9g] Z[%.9g,%.9g] S[%.9g,%.9g] yaw[%d,%d]\n",count,X.l,X.h,Z.l,Z.h,S.l,S.h,A,B);
    sweep(p,X,Z,S,A,B);
    Step r{X,p.input.y,Z};drop(r);
    printf("continuous speed[%.9g,%.9g] yaw[%d,%d]",S.l,S.h,A,B);r.show();puts("");
    for(int i=1;i<=6;i++){
        pushBox(r,60,50);pushBox(r,30,24);
        I a(1e6,-1e6),b=a,s=S+I(-2.86f*i,.16f*i);
        for(int d=(A-513*i)&~15;d<=B+513*i;d+=16){
            a=hull(a,s*sn(d));b=hull(b,s*cs(d));
        }
        for(int q=1;q<=4;q++){
            r.x=r.x+a*.25f+I(-.002f,.002f);
            r.z=r.z+b*.25f+I(-.002f,.002f);
            r.y=r.y+I(1-i);
            if(r.z.h<=-8192){assert(i==5&&q==4);printf("all past boundary i%d q%d z %.9g\n",i,q,r.z.h);return;}
            r.z.l=max(r.z.l,-8191.9995f);
            pushBox(r,150,50);pushBox(r,30,50);
            set<int> fs;
            for(int x=int(r.x.l);x<=int(r.x.h);x++)
            for(int z=int(r.z.l);z<=int(r.z.h);z++){
                float h;
                int f=floorAt(x,r.y.l,z,h);
                fs.insert(f);
                assert(f&&h<r.y.l&&r.y.h+160.f<ceiling(x,z,h));
            }
            printf("i%d q%d",i,q);r.show();printf(" floors");for(int f:fs)printf(" %d",f);puts("");
        }
    }
    assert(false);
}
int main(){
    init();indexCeilings();
    int end=-14336;
    Entry p{};
    assert(startPoint(1597,5151.86084f,5336.13721f,p));
    p.input.a=29696;p.input.s=376;
    auto q=slide303(p.input,0,1.f);
    Exit e{}; Contacts c{};
    assert(roll(p,q,c,e));
    printf("start");p.input.print();printf(" -> q%d hits%s",e.q,c.list(true).c_str());e.end.print();puts("");
    Air air{e.end};
    for(int i=1;i<=60;i++){
       auto [x,y,z,s,a,f]=air.m;
       wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
       float h;f=floorAt(x,y,z,h);
       int dir=i==1?0:i<=22?16384:end;
       int u=air.test(dir);
       if(i==1||i>=31)printf("%d %.12g %.12g %.12g %d %.12g %.12g %.12g %d %d\n",i,x,y,z,f,h,y-h,s,a,u);
       if(u==2){printf("bounce");air.m.print();printf(" vy%.8g\n",air.vy);}
       if(u==1||u==2)continue;
       if(u!=-3)return 2;
       printf("land");air.m.print();puts("");
       assert(startPoint(air.m.f,air.m.x,air.m.z,p));p.input=air.m;
       auto v=slide303(p.input,0,1);
       assert(roll(p,v,c,e));
       printf("reset q%d hits%s",e.q,c.list(true).c_str());e.end.print();puts("");
       envelope(p);
       break;
    }
}
