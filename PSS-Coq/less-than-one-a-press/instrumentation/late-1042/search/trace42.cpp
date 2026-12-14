#include "air.h"
int main(){
 init();auto &w=ts[1037]; auto &u=ts[1189];front={1037,1041,1189};
 int i,n,a,r,j,t;float s;M m;string skip;
 map<string,int> count;
 map<string,double> bp;
 map<string,vector<M>> best;
 auto hit=[&](string k,vector<M> vec,double sc){
   count[k]++;
   if(!bp.count(k)||bp[k]>sc){bp[k]=sc;best[k]=vec;}
 };
 while(cin>>i>>n>>a>>r>>j>>t>>s>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
  getline(cin,skip);if(i!=1189||n>13||m.s>352)continue;
  M test=m;Hist h0;int land=pairCheck(test,h0);
  if(!land)continue;
  for(int y=a;y<a+16;y+=1){
   m.a=y;
   for(auto ep:previous({m,i,0,0})){
    if(ep.w!=1037)continue;
    M p=ep.m; Hist h1; M b=p;int to=pairCheck(b,h1);if(!to)continue;
    hit("post"+to_string(to),{p,m,b},-p.s);
    for(auto ec:previous(ep)){
     if(ec.w!=1189)continue;
     M c=ec.m; Hist h2;M v=c;int ok=pairCheck(v,h2,11);
     if(ok)hit("twist"+to_string(ok),{c,p,m,v},c.s);
    }
    if(y>a&&p.a/16==s16(p.a+1)/16)continue;
    int yaw=s16(2*w.ang-p.a);
    bool done[2]={};
    for(float off=5;off<=148;off+=7){
     M bef{p.x-off*w.x+.985f*p.s*sn(yaw),0,p.z-off*w.z+.985f*p.s*cs(yaw),1-p.s,yaw,0};
     if(!road(bef))continue;
     for(int l=0;l<4;l++){
      M after=bef;Hist h;int k=frame(after,h);
      if(k!=1037&&k!=1042||h.blocks||done[k==1042])break;
      float ds=(after.x-p.x)*(-w.z)+(after.z-p.z)*w.x;
      if(fabsf(ds)<.1){
       M z=after;int ok=pairCheck(z,h);
       if(ok){hit(to_string(k)+"_"+to_string(ok),{bef,after,m,z},bef.s);done[k==1042]=true;break;}
      }
      bef.x+=w.z*ds;bef.z-=w.x*ds;if(!road(bef))break;
     }
    }
   }
  }
 }
 for(auto&[k,vs]:best){printf("%s %d %.8f",k.c_str(),count[k],bp[k]);for(auto&m:vs){printf(" :");m.print();}puts("");}
}
