// At the first paired push, vary the contact quarter, query depth,
// facing and speed. The two complete windows span one brake increment.
// The last, single speed is the known positive control.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"

struct Test {uint64_t on{},pair{},reached{},won{};float best{};};
int main(){
 init();
 for(int base:{280*32768,9224429,9228564}){
  uint64_t total=0,wins=0;
  const int hi=base==9228564?1:4135;
  for(int yaw=-24576;yaw<=-24512;yaw+=16){
   Test test[4][2]{};
   #pragma omp parallel for num_threads(3) schedule(dynamic,1)
   for(int q=1;q<=4;++q){
     for(int i=0;i<hi;++i){
       float v=(base+i)/32768.f;
       float dx=ts[1541].y*(sn(yaw)*v*.25f), dz=ts[1541].y*(cs(yaw)*v*.25f);
       for(float ax:{.01f,8.f,16.f,23.9f,26.f,33.f,46.f})
       for(float az:{.01f,8.f,16.f,23.9f,26.f,33.f,46.f}){
         float x=1456.f-ax-q*dx, z=-2810.f-az-q*dz;
         float h;int fl=floorAt(x,-1900,z,h);
         if(!deck(fl))continue;
         M m{x,h,z,v-4135/32768.f,yaw,fl};
         if(wall(x,h+60,z,50,0)||wall(x,h+30,z,24,0))continue;
         bool clean=true;
         for(int j=1;j<q;++j){
           x+=dx;z+=dz;
           if(wall(x,h+30,z,24,j)||wall(x,h+60,z,50,j)||!deck(floorAt(x,h,z,h))){clean=false;break;}
         }
         if(!clean)continue;
         x+=dx;z+=dz;Pin p;
         wall(x,h+30,z,24,q,p);wall(x,h+60,z,50,q,p);
         if(!p.pairs)continue;
         auto& t=test[q-1][int(p.radius==50)];
         t.on++;
         Pin pp;int e=update(m,pp);
         assert(m.s==v); if(e)continue;
         assert(pp.pairs>0);++t.pair;
         while(m.s<315.1f){Pin p; e=update(m,p);if(e)break;}
         if(m.s>=282)++t.reached;
         if(!e&&m.f==1541&&m.x>=1478&&m.x<1481&&m.z<-2785)++t.won;
         t.best=max(t.best,m.s);
       }
     }
   }
   printf("v %.9f yaw %d\n",base/32768.f,yaw);
   for(int q=0;q<4;q++)for(int k=0;k<2;k++){
     auto t=test[q][k];
     total+=t.on; wins+=t.won;
     if(t.won)assert(yaw==-24544 && q+1==4 && k==0);
     printf(" q%d r%d %lu %lu %lu %lu %.9f\n",q+1,k?50:24,t.on,t.pair,t.reached,t.won,t.best);
   }
  }
  printf("first pairs %lu held %lu\n",total,wins);
  assert(total==500*hi && wins==(hi==1?16:0));
 }
}
