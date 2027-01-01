#define T11_PILLAR_LIBRARY
#include "t11_pillar.cpp"
namespace lategeo{
using namespace pillar;
struct Box {double x0,x1,z0,z1;};
struct Band {double x0,x1,z0,z1;};
Band envelope(int i,int cutoff=0){
 double u=270.961+.151*i,v=260.116-2.851*i;
 double x0=1e9,x1=-1e9,z0=1e9,z1=-1e9;
 int lo=-13819-i*512,hi=-13440+i*512;
 if(cutoff<0)hi=min(hi,cutoff);
 for(int a=lo&~15;a<=hi;a+=16){
   for(auto speed:{u,v}){
     double dx=.25*speed*sn(a),dz=.25*speed*cs(a);
     x0=min(x0,dx);x1=max(x1,dx);z0=min(z0,dz);z1=max(z1,dz);
   }
 }
 return {x0-.001,x1+.001,z0-.001,z1+.001};
}
int drop(int k){int n=0;for(int q=0;q<k;q++)n+=min(18,q/4)*4+(q/4>=19?3:0);return n;}
B height(int k){
  return B(-2398.22f,-2394.35f)+(-.25f*drop(k));
}
void check(){
 map<int,set<int>> found;
 Box b{427.94,444.18,-5712.16,-5704.21};
 for(int k=1;k<=98;k++){
   auto d=envelope((k+3)/4);
   assert(d.x1<0);
   auto test=[&](bool body){
     int j=body?k-1:k;
     auto h=height(j);
     double x0=max(-7990.,b.x0),x1=min(b.x1+(j>72?118:0),-4895.+70*(98-j)+118);
     double z0=max({-7990.,b.z0-(j>72?118:0),-3300.-70*(98-j)-118});
     double z1=min(b.z1,body?-3300.:-3230.);
     if(x0>x1||z0>z1)return;
     for(int off:{body?60:150,30}){
       float r=body&&off==30?24:50;
       for(double x=x0;x<=x1;x+=24)for(double z=z0;z<=z1;z+=24){
          if(hypot(max(0.,4895+x),max(0.,-3300-z-24))>70*(98-j)+118)continue;
          Region a{{float(x-.001),float(min(x1+.001,x+24.001))},h+off,
                    {float(z-.001),float(min(z1+.001,z+24.001))}};

          lists(a,[&](auto& ws){for(auto t:ws)if(contact(a,t,r)!=never)found[t->id].insert(k);});
       }
     }
   };
   if(k%4==1)test(true);
   b.x0+=d.x0;b.x1+=d.x1;b.z0+=d.z0;b.z1+=d.z1;
   test(false);
 }
 for(auto&[id,ks]:found){
   printf("possible %d q%d..%d\n",id,*ks.begin(),*ks.rbegin());
   assert(*ks.begin()>72);
   if(id!=1396&&id!=1397)assert(ts[id].x>=0&&ts[id].z<=0);
 }
}

void later(){
 map<int,set<int>> found;
 for(int k=83;k<=132;k++){
   double z0=-790.-70*(132-k)-118,z1=-3300.+70*(k-82)+118;
   for(int off:{30,60,150}){
     auto h=height(k);
     for(double x=-8191;x<=-4895;x+=32)for(double z=z0;z<=z1;z+=32){
        Region a{{float(x),float(min(-4895.,x+32))},h+off,{float(z),float(min(z1,z+32))}};
        lists(a,[&](auto& ws){for(auto t:ws)if(contact(a,t,50)!=never)found[t->id].insert(k);});
     }
   }
 }
 for(auto&[id,ks]:found){
   printf("later %d q%d..%d\n",id,*ks.begin(),*ks.rbegin());
   auto&t=ts[id];
   if(t.x>0)assert((id==763||id==772||id==779)&&*ks.begin()>=103);
   if(t.z>0){
     if(id==1401||id==1400)assert(*ks.rbegin()<=106&&t.proj==false);
     else assert((id==1402||id==1403)&&t.z<.499&&*ks.rbegin()<=106);
   }
 }
}

void sides(){
 auto&t=ts[1397];
 assert(t.y==0&&t.x<0&&t.z<0&&t.proj);
 assert(abs(hypot(double(t.x),t.z)-1)<.000001);
 assert(abs(double(t.x)*-4895+t.z*-3251.+t.o)<.001);
 for(int id:{1396,1397,1402,1403}){
    auto&u=ts[id];assert(u.x==t.x&&u.y==0&&u.proj);
    assert(abs(u.z)==abs(t.z));
    assert(abs(double(u.x)*-5048+u.z*-2985.+u.o)<.001);
    for(auto v:u.v)assert(id<1400?v.z>=-3251&&v.z<=-2985:v.z>=-2985);
 }
 assert((-t.x)*20>17&&-t.z>.498);
 assert(84*274.2/4+.2<hypot(427.94+4836,5704.21-3251));
 assert(34*70+118<3300-790);
 assert(82*70<hypot(427.94+4895,5704.21-3300));
 for(int q=85;q<=98;q++){
    assert(front({{-4895,-4836},height(q)+150,{-3251,-3230}},1374));
 }
 // Uniform contact in the projected Y,Z triangle of the west face.
 // The caller also requires d within [-50,50] for these coordinates.
 for(int k=85;k<=98;k++)for(int z=-3251;z< -2985;z++){
   bool ok=false;
   for(int off:{150,30})for(int id:{1396,1397}){
     auto u=ts[id];u.x=u.y=u.z=u.o=0;
     auto h=height(k);
     float xl=(50.01f-t.z*(z+1)-t.o)/t.x;
     float xr=(-50.01f-t.z*z-t.o)/t.x;
     Region area{{xl,min(-4895.f,xr)},h+off,B(z,z+1)};
     if(contact(area,&u,50)==always)ok=true;
     lists(area,[&](auto& ws){assert(find(ws.begin(),ws.end(),&ts[id])!=ws.end());});
   }
   if(!ok){printf("hole %d %d\n",k,z);fflush(stdout);abort();}
 }
 puts("west wall and front coverage verified");
}
void headings(){
 for(int k=83;k<=92;k++){
   int cut=k<=88?-7168:k<=89?-6464:-5968,m=(k+3)/4;
   double west=0;
   for(int j=1;j<=k;j++){
     int i=(j+3)/4;
     double val=0;
     for(int a=max(cut-512*(m-i),-13819-512*i)&~15;a<=-13440+512*i;a+=16)
       val=max(val,-.25*(270.961+.151*i)*sn(a));
     west+=val+.001;
   }
   printf("q%d yaw >= %d permits west %.4f\n",k,cut,west);
   assert(west<5322.94);
   assert(cut+512*(33-m)<=0);
   if(k>89)continue;
   double change=0;
   for(int j=k+1;j<=k+9;j++){
     int i=(j+3)/4;
     double min_dx=1e4;
     for(int a=(-13819-512*i)&~15;a<cut+512*(i-m);a+=16){
       double v=.25*(260.116-2.851*i);
       if(a>=0)abort();
       min_dx=min(min_dx,-v*sn(a)-.001);
       assert(v*(ts[1397].x*double(sn(a))+ts[1397].z*double(cs(a)))>.05);
     }
     change+=min_dx;
   }
   assert(change>211.0);
 }
}
void floors(){
 set<int> found;
 for(auto&t:ts)if(t.id&&t.y>.01f){
   int xl=8192,xh=-8192,zl=8192,zh=-8192;
   for(auto v:t.v){
     xl=min(xl,v.x);xh=max(xh,v.x);
     zl=min(zl,v.z);zh=max(zh,v.z);
   }
   for(int x=max(-8191,xl);x<=min(8191,xh);x++)
   for(int z=max(-8191,zl);z<=min(-650,zh);z++)if(t.contains(x,z)){
     float h=t.floor(x,z);
     if(h>=-4633.f&&h<=-4128.f){
       assert(t.id==1410||t.id==1417||t.id==1585);
       assert(!t.x&&z>=-789);
       found.insert(t.id);
     }
   }
 }
 printf("live supports at movement 34, Z column <= -650:");
 for(auto id:found)printf(" %d",id);
 puts("");
}
}
#ifndef T11_LATEGEO_LIBRARY
int main(){
 init();lategeo::check();lategeo::later();lategeo::sides();lategeo::headings();lategeo::floors();
}
#endif
