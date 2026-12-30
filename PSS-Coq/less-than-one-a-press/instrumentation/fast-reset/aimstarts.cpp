#if defined(NDEBUG) || defined(__FAST_MATH__)
#error Keep asserts and normal float arithmetic.
#endif
#define PSS_FRESH14_LIBRARY
#include "fresh14.cpp"

constexpr float goalZ=-497.40478515625f;
struct StartBox{
  I x,y,z,v;int lo,hi;
  bool has(M p)const{
     return x.meets(p.x)&&y.meets(p.y)&&z.meets(p.z)&&v.meets(p.s)&&lo<=p.a&&p.a<=hi;
  }
};
const StartBox west{{1442,1451},{-1945,-1938},{-2742,-2670},{303,305},-4522,-3937};
const StartBox east{{2303,2304},{-1945,-1938},{-2732,-2731},{303,305},7900,8050};
// The release table's two high groups have Y in [-1945,-1938].
// Only update 40 or 41 can reach the target after a valid floor test.
// Even granting the later update, no unwrapped endpoint differing by a
// whole turn is accessible. Bound heading from the two ends together.
bool reject(StartBox b,int n,int limit=16){
  Step p{b.x,b.y,b.z};
  for(int j=1;j<=n;j++){
    int lo=max(b.lo-513*j,-4384-513*(n-j));
    int hi=min(b.hi+513*j,-4384+513*(n-j));
    I speed(max(b.v.l-2.86f*j,259.49295f-.16f*(n-j))-.01f,
            min(b.v.h+.16f*j,259.49295f+2.86f*(n-j))+.01f);
    I dx(9999,-9999),dz=dx;
    for(int a=lo&~15;a<=hi;a+=16){
       dx=hull(dx,speed*sn(a)*.25f);dz=hull(dz,speed*cs(a)*.25f);
    }
    assert(dz.l>0);
    if(j>limit)continue;
    pushBox(p,60,50);pushBox(p,30,24);
    for(int q=0;q<4;q++){
       p.x=p.x+dx;p.z=p.z+dz;p.y=p.y+max(-18.75f,1.f-j);
       assert(p.x.l> -8191&&p.x.h<8191&&p.z.l> -8191&&p.z.h<8191);
       pushBox(p,150,50);pushBox(p,30,50);
    }

  }
  assert(p.y.h+150<=-2200);
  printf("%d lower %.4f\n",n,p.z.l);return p.z.l>=-497;
}

void barrier(int ceiling,int cutoff){
  // Each wall distance and projected hit test sees the ORIGINAL X and Z.
  // Count every possible negative-Z hit, including contacts on shared edges.
  // The sweep covers all heights reached by the two probes, across all cells.
  int bad=0;float low=1e7;
  for(int x=-8192;x<8192;x+=32)for(int z=(cutoff/32-1)*32;z<8192;z+=32){
    if(z+32<cutoff)continue;
    I X(x,x+32),Z(max(z,cutoff),z+32),out=Z;
    for(auto& tri:ts){auto t=&tri;if(!t->id||fabs(t->y)>.01)continue;
       if(t->z>=0 || t->low> ceiling)continue;
       I Y(t->low,min(t->high,ceiling));
       I d=X*t->x+Y*t->y+Z*t->z+t->o;
       if(d.l>50||d.h< -50)continue;
       I u=t->proj?Z*(-1):X;
       bool skip=false;
       for(int j=0;j<3;j++){
          I side=(t->h[j]-Y)*t->du[j]-(t->u[j]-u)*t->dh[j];
          if(!t->pos)side=side*(-1);
          if(side.l>0)skip=true;
       }
       if(skip)continue;
       out=out+I(0,50-max(-50.f,d.l))*t->z;
    }
    if(out.l<Z.l)low=min(low,out.l);
    if(out.l<cutoff)bad++;
  }
  printf("bad %d, min after possible negative %.4f\n",bad,low);
  assert(!bad);
}

// Tables under the generous early-slide action override.
void verify(const string& dir){
   for(int i:{0,1}){
      string name=i?"return303_64_2_2.txt":"return303_compare.txt";
      ifstream f(dir+"/"+name);string line;int cnt=0;
      while(getline(f,line)){
        istringstream a(line);int file,t,w,orig,relative,edge,q;float mag;
        M m,r;string src;
        assert(a>>src>>file>>t>>w>>orig>>m.x>>m.y>>m.z>>m.s>>m.a>>relative>>mag>>edge>>q>>r.f>>r.x>>r.y>>r.z>>r.s>>r.a);
        if(i){assert(west.has(r)||east.has(r));cnt++;}
        else if(orig==1263){
            assert(r.z>=3000&&r.a>=1100&&r.a<=1430&&r.y< -950&&r.s>240);cnt++;
            for(int j=1;j<=54;j++){
                int lo=max(1100-513*j,-4384-513*(54-j));
                int hi=min(1430+513*j,-4384+513*(54-j));
                assert(lo>=-16368&&hi<16384);
            }
        }
        else if(orig==1510){
            assert(r.x>931&&r.z< -5585&&r.y< -2368&&r.s<275&&r.a>=-12464&&r.a<=-11663);
        }
      }
      assert(cnt==(i?143051:41));
   }
}
// Enclose slide303 for the entire fast return interval. Use all
// normalized side controls and independently grant the full loss
// interval. Keep the two rounded operations in the normalization.
void first1541(){
   auto mul=[](I a,I b){return hull(a*b.l,a*b.h);};
   auto len=[&](I x,I z){
       assert(x.h<0&&z.l>0);
       I d=mul(x,x)+mul(z,z);return I(sqrtf(d.l),sqrtf(d.h));
   };
   auto div=[](I a,I b){
       assert(b.l>0);
       return hull({a.l/b.l,a.h/b.l},{a.l/b.h,a.h/b.h});
   };
   auto &t=ts[1541];
   float g=10.f*sqrtf(t.x*t.x+t.z*t.z);
   for(int i=0;i<8;i++)for(int j=0;j<64;j++){
       I v(296.5f+i*.125f,296.5f+(i+1)*.125f);
       I side(-1.f+j/32.f,-1.f+(j+1)/32.f);
       I u=v*sn(-4196),w=v*cs(-4196),n=len(u,w);
       u=u+mul(w,side)*.05f;
       w=w-mul(u,side)*.05f;
       I d=len(u,w),loss(.9399f,1.00001f);
       I x=mul(div(mul(u,n),d)+g*sn(t.ang),loss);
       I z=mul(div(mul(w,n),d)+g*cs(t.ang),loss);
       I speed=len(x,z),dx=x*.25f*t.y,dz=z*.25f*t.y;
       assert(speed.l>=272&&speed.h<=304);
       assert(dx.l>=-36&&dx.h<=-21&&dz.l>=55&&dz.h<=75);
   }
}
int main(int argc,char**argv){
   assert(argc==2);setup();verify(argv[1]);barrier(-2200,-497);barrier(-700,3000);
   for(auto b:{west,east})for(int n:{40,41})assert(reject(b,n));
   // Grant all 855 fast 1541 matches an aligned fresh slide.
   first1541();
   Step s{{1476-36,1477-21},{-1943,-1942},{-2789+55,-2783+75}};
   pushBox(s,30,24);pushBox(s,60,50);
   printf("new release ");s.show();puts("");
   for(int v=272;v<=300;v+=4){
       StartBox near{s.x,s.y,s.z,{float(v),float(v+4)},-4708,-3684};
       assert(reject(near,40,16));
   }
}
