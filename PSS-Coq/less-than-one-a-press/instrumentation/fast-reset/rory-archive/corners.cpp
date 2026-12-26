// Supplied positions and headings. The final probe can already be falling.
// This preserves two preliminary geometry screens. See the accompanying notes.
#define PSS_RORY_STRIP_LIBRARY
#include "../rory_strip.cpp"

void lower_grid(){
 #pragma omp parallel for schedule(dynamic,1)
 for(int a=-32768;a<=-16400;a+=16){
  float low=999,peak=0,at=0; int oks=0;
  for(int j=160;j<=3150;j++){
   M m={1479.9991455078125f,-1942.6053467f,-2786.16455078f,.1f*j,a,1541};
   int i=trial(m,315.1f);
   if(i>0&&m.x>1478&&m.x<1481&&m.z<-2785) {low=min(low,j*.1f);oks++;}
   if(j<=1350&&m.s>peak)peak=m.s,at=j*.1f;
  }
  if(oks||peak>140)printf("%d %.4f %d %.6f %.6f\n",a,low,oks,peak,at);
 }
}

void two_corners(){
 for (int corner:{0,1})for(int a=-24640;a<=-24512;a+=16){
  float peak=0,start=0;int total=0,at=0,wr=0;
  for(int j=160;j<=1350;j++){
   M m={1480.f,ts[1220].floor(1480,-1644),-1644.f,j*.1f,a,1220};
   if(corner)m={1480.f,ts[1541].floor(1480,-2786),-2786.f,j*.1f,a,1541};
   int i=0,r=0;while(++i<2800&&m.s<330){Pin p;r=update(m,p);if(r)break;}
   if(m.s>peak)peak=m.s,start=j*.1f,wr=r,at=i;
   if(m.s>300)total++;
  }
  printf("%d %d %f %f %d %d %d\n",corner,a,start,peak,at,wr,total);
 }
}

int main(int argc,char **argv){
 if(argc!=2 || (string(argv[1])!="low" && string(argv[1])!="arch")){
  cerr << "Choose low or arch\n";
  return 1;
 }
 init();
 if(string(argv[1])=="low")lower_grid();else two_corners();
}
