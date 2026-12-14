#include "air.h"
int main(){
 init();
 string tag;M from;
 int n;
 while(cin>>tag>>n>>from.x>>from.y>>from.z>>from.s>>from.a>>from.f){
  if(tag!="angle" || n<3696||n>3702)continue;
  vector<tuple<float,int,int,M>> res;
  long total=0,cnt=0,land=0;float best=9999;int bestyaw=0,first=0;M last={};
  int lo=vector<int>{-10350,-10350,-10350,-8950,-8950,-8950,-14600}[n-3696];
  int hi=lo+1900;
  #pragma omp parallel for num_threads(4) schedule(dynamic) reduction(+:total,cnt,land)
  for(int aa=lo;aa<hi;aa+=2){
   if(aa%16&&s16(2*(n>=3699?-10825:23664)-aa)/16==s16(2*(n>=3699?-10825:23664)-aa+2)/16 && n!=3702)continue;
   if(n==3702&&aa%16)continue;
   for(int i=30400;i<=34800;i++){
    M v=from;v.s=i*.01f*(n>=3699&&n<=3701?-1:1);v.a=aa;
    M b=v;Hist h;total++;
    int ok=0;
    for(int j=0;j<9-(n-3696)+2;j++){int w=frame(b,h);if(w<0){ok=w==-1&&h.pair;break;}}
    if(!ok)continue;
    cnt++;
    if(b.x<=919||!checkAir(b))continue;
    land++;
    #pragma omp critical
    {
     if(best>fabsf(v.s)){best=fabsf(v.s);bestyaw=aa;first=h.blocks;last=b;}
     if(res.size()<20000)res.push_back({v.s,aa,h.blocks,b});
    }
   }
  }
  printf("%d %ld %ld %ld %.9g %d %d",n,total,cnt,land,best,bestyaw,first);last.print();puts("");fflush(stdout);
  for(auto &[s,a,blocks,b]:res) if(fabsf(s)<best+.5f) {fprintf(stderr,"%d %.9g %d %d",n,s,a,blocks);b.print(stderr);fprintf(stderr,"\n");}
 }
}
