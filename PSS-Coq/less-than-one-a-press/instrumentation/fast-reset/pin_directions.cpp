// Speed is measured before the first braking update at this position.
// The 1024 table representatives do not cover every low-bit wall branch.
#define PSS_RORY_STRIP_LIBRARY
#include "rory_strip.cpp"
M corner(float s,int a){return {1479.9991455078125f,-1942.6053466796875f,-2786.16455078125f,s,a,1541};}
int main(){
 init(); vector<array<unsigned,4>> hist(1024); vector<float> best(1024);
 #pragma omp parallel for num_threads(3) schedule(dynamic,4)
 for(int y=0;y<1024;++y){
   int a=-32768+y*16;
   for(int i=0;i<4135;++i){
     M m=corner(280.f+i/32768.f,a);int r=0;
     while(m.s<315.1f){Pin p;r=update(m,p);if(r)break;}
     ++hist[y][r==0?3:m.s>=282?2:m.s>=281?1:0];best[y]=max(best[y],m.s);
   }
 }
 array<uint64_t,4> count{};
 for(int i=0;i<1024;++i){
   auto h=hist[i];
   for(int j=0;j<4;j++)count[j]+=h[j];
   if(h[1]||h[2]||h[3]) printf("yaw %d %u %u %u %u best %.9f\n",-32768+i*16,h[0],h[1],h[2],h[3],best[i]);
 }
 assert(count[2]==559 && count[3]==0);
 printf("all");for(auto n:count)printf(" %lu",n);puts("");
}
