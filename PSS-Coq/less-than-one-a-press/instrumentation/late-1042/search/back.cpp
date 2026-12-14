#include "motion.h"
using V=pair<float,float>;
float dot(Tri&w,float x,float z){return w.x*x+w.z*z;}
float distance(const M&m,Tri&w){return m.x*w.x+m.z*w.z+w.o;}
bool road(M&m){
 if(!inrange(m.x,m.z))return false;
 for(auto t:grid[box(m.x,m.z)].f){
  if(t->id<1370||t->id>1650||!t->contains(m.x,m.z))continue;
  m.f=t->id;m.y=t->floor(m.x,m.z);return true;
 }
 return false;
}
struct Entry{
 M m;int w,frames;float miss;
};
vector<int> front={1034,1037,1041,1044,1048,1050,890,1183,1185,1187,1189,1191,1193,1184,1196,1198,1200,1008,1009,1014,1022,1026,1035};
float dmin(Tri&u,const M&p){
 return hypotf(max({p.x-max({u.v[0].x,u.v[1].x,u.v[2].x}),min({u.v[0].x,u.v[1].x,u.v[2].x})-p.x,0.f}),
   max({p.z-max({u.v[0].z,u.v[1].z,u.v[2].z}),min({u.v[0].z,u.v[1].z,u.v[2].z})-p.z,0.f}));
}
vector<Entry> previous(Entry e){
 auto &w=ts[e.w]; auto m=e.m; s16 a=2*w.ang-m.a;
 float u=sn(a)*(m.s<0?1:-1),v=cs(a)*(m.s<0?1:-1),speed=fabs(m.s);
 int top=8;
 vector<Entry> res;
 for(int i:front){
  auto &t=ts[i];
  if(fabsf(t.y)>.01||dot(t,u,v)<.483)continue;
  float co=dot(w,t.x,t.z);
  if(fabsf(co)<.02)continue;
  for(int n=1;n<=top;n++){
   float dl=(speed+(n-1)*.5f)*n;
   float len=dl*.982f;
   float loss=(distance(m,t)-50-dot(t,u,v)*len)/co;
   float slack=(.066f*dl+2)/fabsf(co);
   if(loss < -slack || loss > 350+slack)continue;
   M p{m.x-u*len-loss*w.x,0,m.z-v*len-loss*w.z,m.s<0?speed+n:-speed-n,a,0};
   if(dmin(t,p)>120+slack)continue;
   float miss=1e9;
   int real=0;
   for(int rep=0;rep<6;rep++){
    if(dmin(t,p)>195)break;
    if(!road(p))break;
    M b=p;int wall=0;
    for(int k=1;k<=n;k++){
     wall=frame(b);
     if(wall)break;
    }
    float ds=(b.x-m.x)*(-w.z)+(b.z-m.z)*w.x;
    miss=hypotf(b.x-m.x,b.z-m.z);
    if(wall>0&&b.s==m.s&&b.a==m.a&&miss<.010f){
     real=wall;break;
    }
    if(wall<0||abs(ds/co)>120)break;
    p.x+=t.z*(ds/co);p.z-=t.x*(ds/co);
   }
   if(real && dmin(t,p)<=82 && (p.z>=min({t.v[0].z,t.v[1].z,t.v[2].z})+min(t.z*100,0.f)-.01 && p.z<=max({t.v[0].z,t.v[1].z,t.v[2].z})+max(t.z*100,0.f)+.01) && (p.x>=min({t.v[0].x,t.v[1].x,t.v[2].x})+min(t.x*100,0.f)-.01 && p.x<=max({t.v[0].x,t.v[1].x,t.v[2].x})+max(t.x*100,0.f)+.01))res.push_back({p,i,n,miss});
  }
 }
 return res;
}
map<string,long> cnt;
map<string,vector<Entry>> best;
map<string,double> score;
int mx;
void trace(vector<Entry>&path,string k,int depth){
 cnt[k]++;
 auto p=path.back();
 // Scores stored for the least required speed at this predecessor.
 double cost=fabs(p.m.s);
 if(!best.count(k)||score[k]>cost){score[k]=cost;best[k]=path;}
 if(depth==0||cost>=363)return;
 auto prev=previous(p);for(auto &v:prev){
  path.push_back(v);trace(path,k+"-"+to_string(v.w),depth-1);path.pop_back();
 }
}
int main(int argc,char**argv){
 init();int depth=atoi(argv[1]),shots=atoi(argv[2]);float upper=atof(argv[3]);int advances=atoi(argv[4]);
 int i,n,a,r,j,b;float s;M m;string skip;
 while(cin>>i>>n>>a>>r>>j>>b>>s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
  getline(cin,skip);if(n!=shots||m.s>upper)continue;
  for(int y=a;y<a+16;y+=advances){m.a=y;
   vector<Entry> path={{m,i,n,0}};trace(path,to_string(i),depth);
  }
 }
 for(auto &[k,v]:best){printf("%s %ld %g",k.c_str(),cnt[k],score[k]);for(auto &e:v){printf(" : %d",e.frames);e.m.print();}puts("");}
 return 0;
}
