// Run from the local corner-study directory, once for each third_aim.py seed file.
// Z sorting is only a proposed replay order. The controller confirmations are in third_aim.py.
#define main archive_main
#include "rory_approach.cpp"
#undef main
struct Probe {
 bool hit=false;
 void touch(int,float,int i,float,float,float){hit|=i==894;}
 void step(int,float,float,float,int,float,float){}
};
struct Launch {int x,y,u,v; M b; int cam;};
int main(int argc,char**argv) {
 assert(argc==2);
 init();
 vector<Launch> seeds;
 Launch a; auto &m=a.b;
 ifstream src(argv[1]);
 while(src>>a.x>>a.y>>a.u>>a.v>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>a.cam)seeds.push_back(a);
 vector<Stick> sticks; Stick k;
 ifstream angles("../joint3603/angles");
 while(angles>>k.a>>k.x>>k.y)sticks.push_back(k);
 assert(sticks.size()==7784 && seeds.size()==4422);
 int count=0,returned=0;
 #pragma omp parallel for num_threads(3) reduction(+:count,returned)
 for (int i=0;i<int(seeds.size());i++){
    auto a=seeds[i];
    bool seen[4097]={};
    for (auto v:sticks){
       M m=a.b;
       int delta=clamp(int(s16(v.a+a.cam-m.a)),-2048,2048);
       if(seen[delta+2048])continue;
       seen[delta+2048]=true;
       m.a=s16(m.a+delta);
       m.s=(m.s+1.1f)-1.f;
       Track z; int h=frame(m,z);
       if((h!=0 && h!=-3) || ts[m.f].y<.9998477f) continue;
       if(h==-3 && abs(int(s16(ts[z.last].ang-m.a)))<0x71c8)m.a=s16(ts[z.last].ang+32768);
       count++;
       int last=0;
       for(int j=3612;j<3750 && abs(m.s)>240;j++){
           Probe p;
           int w=frame(m,p);
           if(w>0)last=w;
           if(p.hit || (w==-1 && last==1188 && m.x<=1456 && m.x>1354 && m.z>-2810 && m.z<-2660)){
               returned++;
               printf("%d %d %d %d %d %d %.10f %.10f %.10f %d %d %d\n",a.x,a.y,a.u,a.v,v.x,v.y,m.z,m.x,m.s,j,p.hit,last);
           }
           if(w<0 || (w==1188 && m.a!=-4196))break;
       }
    }
 }
 cerr<<count<<" "<<returned<<"\n";
}
