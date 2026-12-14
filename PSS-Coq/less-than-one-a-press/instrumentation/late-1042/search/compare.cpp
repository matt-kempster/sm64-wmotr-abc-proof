#include "motion.h"
int main(int argc,char**argv){
 init();
 ifstream fin(argc>1?argv[1]:"compare");
 M m={},r;string name,old;float vx,vy,vz;int i,act,j=0,ba=0,tot=0;
 Verbose v;
 while(fin>>name>>i>>r.x>>r.y>>r.z>>vx>>vy>>vz>>r.s>>r.a>>act>>r.f){
  if(name==old&&i==j+1){
   auto p=m;int w=frame(m);
   if(m.x!=r.x||m.y!=r.y||m.z!=r.z||m.s!=r.s||m.a!=r.a||m.f!=r.f){
    if(ba++<5){printf("%s %d %d before",name.c_str(),i,w);p.print();printf("\n got");m.print();printf("\n ref");r.print();printf("\n");if(argc>2)frame(p,v);}
   }
   tot++;
  }
  m=r;old=name;j=i;
 }
 printf("compared %d mismatch %d\n",tot,ba);
}
