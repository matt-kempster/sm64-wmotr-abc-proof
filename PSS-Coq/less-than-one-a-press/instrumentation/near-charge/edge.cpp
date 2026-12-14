// Exploratory horizontal return screen using the same static surfaces as
// late-1042. Only the first quarter in each of the two actions is modeled.
#include "../late-1042/search/motion.h"

struct Probe{
 int ids[24]={},k=0;
 void touch(int q,float r,int i,float x,float z,float y){
  if(k<24)ids[k++]=i;
 }
};
using Seg=array<int,6>;
Seg edge(Pt p,Pt q){
 if(tie(q.x,q.y,q.z)<tie(p.x,p.y,p.z))swap(p,q);
 return {p.x,p.y,p.z,q.x,q.y,q.z};
}
struct Best{
 float error=1e9;long long tried=0,exits=0,land=0,near=0;
 float x,y,z,gx,gz,ex,ez,proj;int a,b,f;Probe touch;
};
int main(int argc,char**argv){
 if (argc != 4 || atof(argv[1]) <= 0 || atoi(argv[2]) <= 0) {
   fprintf(stderr, "usage: edge SPEED ANGLE_SPACING MODE\n");
   return 1;
 }
 init();
 float speed=atof(argv[1]);
 // 1 includes shared seams, 2 also samples fractional X and Z, 4 uses the
 // shallow projection band and small gain of a forward air update.
 int step=atoi(argv[2]),mode=atoi(argv[3]);
 map<Seg,int> count;
 for(auto &t:ts)if(t.id&&t.y>.01f)for(int j=0;j<3;j++)count[edge(t.v[j],t.v[(j+1)%3])]++;
 long long cells=0,tests=0,falls=0,lands=0,near=0;
 int sources=0;
 for(auto &t:ts){
   if(!t.id||t.y<.2923717f||hypot(t.x,t.z)<((mode&4)?.0174f:.065f))continue;
   // Truncation changes the floor triangle near some edges. Keep a
   // one-unit neighborhood on the floor side of every sampled seam.
   set<pair<int,int>> points;
   for(int j=0;j<3;j++){
    Pt p=t.v[j],q=t.v[(j+1)%3];
    if(!(mode&1)&&count[edge(p,q)]>1)continue;
    int L=max(abs(q.x-p.x),abs(q.z-p.z));
    if(!L)continue;
    for(int i=0;i<=L;i++){
      int x=lround(p.x+(q.x-p.x)*double(i)/L),z=lround(p.z+(q.z-p.z)*double(i)/L);
      for(int dx=-1;dx<=1;dx++)for(int dz=-1;dz<=1;dz++)if(t.contains(x+dx,z+dz))points.emplace(x+dx,z+dz);
    }
   }
   Best best;
   if(points.empty())continue;
   sources++;
   // Motion directions are independent variables rather than stick inputs.
   // Keep finer spacing within 288 angle units of the four cardinal axes.
   vector<int> angles;
   for(int i=-32768;i<32768;i+=16){
     if(i%step&&(abs((i+32768+8192)%16384-8192)>288))continue;
     float d=t.x*sn(i)+t.z*cs(i);
     if(mode&4?(d>=-.035f&&d<=.06f):d>=.065f)angles.push_back(i);
   }
   for(auto [ix,iz]:points){
    float Y=t.floor(ix,iz),h=0;
    if(floorAt(ix,Y,iz,h)!=t.id)continue;
    // Require a local wall, opposing the slope in the backward test.
    bool has=false;
    for(int a=cell(ix-182);a<=cell(ix+182)&&!has;a++)
    for(int b=cell(iz-182);b<=cell(iz+182)&&!has;b++){
     if(a<0||a>=dim||b<0||b>=dim)continue;
     for(auto w:grid[a+dim*b].w){
       if(w->high<Y+24||w->low>Y+155)continue;
       if(!(mode&4)&&t.x*w->x+t.z*w->z>-.02f)continue;
       if(fabsf(ix*w->x+iz*w->z+Y*w->y+w->o)<205)has=true;
     }
    }
    if(!has)continue;
    cells++;
    auto tryPoint=[&](float x,float z){
     wall(x,Y+60,z,50,0,nq);wall(x,Y+30,z,24,0,nq);
     float H;
     if(floorAt(x,Y,z,H)!=t.id||fabsf(H-Y)>.01f)return;
     for(auto a:angles){
      best.tried++;
      float X=x+t.y*(speed*.25f*sn(a)), Z=z+t.y*(speed*.25f*cs(a));
      Probe obs;
      wall(X,Y+30,Z,24,1,obs);wall(X,Y+60,Z,50,1,obs);
      int f=floorAt(X,Y,Z,H);
      if(!f||Y<=H+100)continue;
      best.exits++;
      float ax=X,az=Z;
      wall(ax,Y+60,az,50,0,obs);wall(ax,Y+30,az,24,0,obs);
      int k=obs.k;
      // Try fifteen neighboring headings in air. These are geometric
      // alternatives and need not be supplied by any legal controller.
      for(int d=-896;d<=896;d+=128){
        obs.k=k;int b=a+d;
        float ex=ax+(speed+((mode&4)?.15f:-.85f))*.25f*sn(b),ez=az+(speed+((mode&4)?.15f:-.85f))*.25f*cs(b);
        wall(ex,Y+150,ez,50,1,obs);wall(ex,Y+30,ez,50,1,obs);
        auto dest=floorAt(ex,Y,ez,H);
        if(!dest||Y>H+.001f)continue;
        best.land++;
        float err=hypotf(x-ex,z-ez);
        if(err<3)best.near++;
        if(best.error>err){
         best.error=err;best.x=x;best.y=Y;best.z=z;
         best.gx=X;best.gz=Z;best.ex=ex;best.ez=ez;best.a=a;best.b=b;
         best.proj=t.x*sn(a)+t.z*cs(a);best.f=dest;best.touch=obs;
        }
      }
     }
    };
    tryPoint(ix,iz);
    if(mode&2){
      float dx=ix<0?-.98f:.98f,dz=iz<0?-.98f:.98f;
      tryPoint(ix+dx,iz);tryPoint(ix,iz+dz);tryPoint(ix+dx,iz+dz);
    }
   }
   tests+=best.tried;falls+=best.exits;lands+=best.land;near+=best.near;
   if(best.error<30){
    auto &v=best;
    printf("%d %.4f %lld %.4f : %.5f %.5f %.5f -> %.5f %.5f -> %.5f %.5f %d : %d %d :",t.id,v.error,v.near,v.proj,v.x,v.y,v.z,v.gx,v.gz,v.ex,v.ez,v.f,v.a,v.b);
    for(int j=0;j<v.touch.k;j++)printf(" %d",v.touch.ids[j]);puts("");fflush(stdout);
   }
 }
 printf("sources %d cells %lld tests %lld falls %lld land %lld near %lld\n",sources,cells,tests,falls,lands,near);
}
