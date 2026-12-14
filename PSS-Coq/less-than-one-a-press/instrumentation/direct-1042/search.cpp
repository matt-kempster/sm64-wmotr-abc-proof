// Exploratory inverse search. Only verify.py checks the actual pickup.
// Each line records a new best for a stage. The full paths have tag 12000 or 13000.
#include "../late-1042/search/air.h"

// Estimate speed using only ground travel. The frame simulation below
// checks the wall pushes and floor changes for every retained candidate.
void travel(M &b,int n,float &dx,float &dz){
 float xx=b.x, zz=b.z, s=b.s;int fl=b.f;float y=b.y;
 for(int j=0;j<n;j++){
  if(j%4==0)s-=1;
  float u=ts[fl].y*.25f;xx+=(s*sn(b.a))*u;zz+=(s*cs(b.a))*u;
  if(j+1<n){
   float h=0;fl=floorAt(xx,y,zz,h);
   if(!fl||h< -4200){fl=1510;h=-2369;}
   y=h;
  }
 }
 dx=xx;dz=zz;
}

struct Look{
 int hits=0,got=0,last=0,idx=0;
 float xx=0,zz=0;
 void step(int,float,float,float,int,float,float){idx++;last=0;}
 void touch(int q,float r,int i,float a,float b,float y){
   if(last==903&&i==1034&&q){got=idx;xx=a;zz=b;}
   last=i;if(i==1041)hits++;
 }
};
// Estimate the start of a leg on the radius-50 wall line.
M backline(M m,int t,int f,int yaw){
 auto &w=ts[1189],&u=ts[t];float x=-sn(yaw),z=-cs(yaw);
 float d=(m.s+(f-1)*.5f)*f*.985;
 float off=(distance(m,u)-50-d*dot(u,x,z))/dot(u,w.x,w.z);
 return M{m.x-d*x-off*w.x,0,m.z-d*z-off*w.z,-m.s-f,yaw,0};
}

// Replay the local speed and facing grid from the measured 1508 position.
// The aliases from the high 12 yaw bits can split after a reflection,
// so compare the table indices for all three legs.
int fixed1508() {
    set<tuple<int, int, int>> seen;
    for (int yaw = -9776; yaw >= -9920; --yaw) {
        int c = s16(2 * ts[1042].ang - yaw);
        int d = s16(2 * ts[1189].ang - c);
        if (!seen.emplace(yaw >> 4, c >> 4, d >> 4).second) continue;
        for (int i = 0; i < 256; ++i) {
            float speed = 1 + 335.896f + i / 256.f;
            M p{1839.48035f, -2261.21655f, -5685.48877f, speed, yaw, 1508};
            Look obs;
            if (frame(p, obs) || frame(p, obs) != 1042) continue;
            if (frame(p, obs) || frame(p, obs) || frame(p, obs) != 1189) continue;
            if (frame(p, obs) || frame(p, obs) || frame(p, obs) != -1) continue;
            if (obs.got != 32 || p.x < 919 || !checkAir(p)) continue;
            printf("1508 %d %.9f", yaw, speed);
            p.print();
            puts("");
            break;
        }
    }
    return 0;
}

int main(int argc,char**argv){
 init();
 if (argc > 1 && string(argv[1]) == "fixed1508") return fixed1508();
 int wanted=argc>1?atoi(argv[1]):1042;
 auto &w=ts[1189],&u=ts[wanted];
 map<int,int> counts;map<int,double> mins;
 auto show=[&](int k,double cost,auto fn){
  if(!counts[k]++||cost<mins[k]){
   mins[k]=cost;printf("%d %.9f",k,cost);fn();puts("");}
 };
 fprintf(stderr,"angles %d %d\n",w.ang,u.ang);
 // Fit a departure from 1189 to the desired quarter-step query at T11.
 for(int n:{12,13})for(int yaw=n==12?-13600:-14480;yaw<=(n==12?-12768:-13600);yaw+=16){
  float dx=sn(yaw),dz=cs(yaw);
  for(int zi=0;zi<=185;zi++)for(int xi=0;xi<=180;xi++){
   float X=918.9998f-xi*.035f,Z=-5600.415f+.02f*zi+.654f*(919-X);
   if (n==13&&xi>15)continue;
   float len=(X*w.x+Z*w.z+w.o-50)/(dx*w.x+dz*w.z);
   M m{X-len*dx,-2240,Z-len*dz,len*4/n/.985f+n*.125f,yaw,0};
   if(!road(m)||m.s>340||m.s<309)continue;
   for(int it=0;it<5;it++){float x,z;travel(m,n,x,z);m.s+=((X-x)*dx+(Z-z)*dz)*4/n/.984f;}
   M a=m;Look h;
   for(int i=0;i<(n+3)/4;i++)if(frame(a,h))break;
   if(h.got!=n||a.x<919||a.y<-2600)continue;
   show(n,a.s,[&]{m.print();a.print();printf(" %.6f %.6f",h.xx,h.zz);});
   // Then solve for the preceding turn, three full updates before 1189.
   constexpr int f=3;
   for(int flip: {0,1}){
    int ang=s16(2*w.ang-yaw-flip*15);
    M p=backline(m,wanted,f,ang);
    show(100*n,p.z,[&]{p.print();m.print();});
    if(p.x>1380||p.z> -5200)continue;
    for(int rep=0;rep<5;rep++){
     if(!road(p))break;
     M b=p;Look g;int r=0;
     for(int i=0;i<f;i++){r=frame(b,g);if(r)break;}
     if(r!=1189||b.a<yaw||b.a>=yaw+16)break;
     float diff=(b.x-m.x)*(-w.z)+(b.z-m.z)*w.x;
     if(fabs(diff)<.005f){
       M end=b; for(int i=0;i<(n+3)/4;i++)if(frame(end,g))break;
       if(end.x<919||!g.got)break;
       show(n*10,end.s,[&]{p.print();b.print();end.print();});
       int ia=s16(2*u.ang-p.a);

       if(counts[n*1000]&&end.s>mins[n*1000]+.0002)break;
       // Move upstream one more update and check both turns in sequence.
       for(float off=2;off<258;off+=8){
        M from{p.x-off*u.x+.985f*p.s*sn(ia),0,p.z-off*u.z+.985f*p.s*cs(ia),1-p.s,ia,0};
        for(int k=0;k<4;k++){
         if(!road(from))break;
         M after=from;Look obs;
         int wall=frame(after,obs);if(wall!=wanted)break;
         float delta=(after.x-p.x)*(-u.z)+(after.z-p.z)*u.x;
         if(fabs(delta)<.003f){
          M fin=after;int turn=0;
          for(int i=0;i<f;i++)turn=frame(fin,obs);
          if(turn!=1189)break;
          M between=fin;int air=0;for(int i=0;i<(n+3)/4;i++){air=frame(fin,obs);if(air)break;}
          if(fin.x>=919&&air==-1&&obs.got==4+4*f+n&&checkAir(fin)){
            show(n*1000,fin.s,[&]{from.print();after.print();between.print();fin.print();printf(" %.6f %.6f %d",obs.xx,obs.zz,obs.hits);});
            off=300;
          }
          break;
         }
         from.x+=u.z*delta;from.z-=u.x*delta;
        }
       }
       break;
     }
     p.x+=u.z*diff/dot(w,u.x,u.z);p.z-=u.x*diff/dot(w,u.x,u.z);
    }
   }
  }
 }
 for(auto[k,v]:counts)fprintf(stderr,"%d %d %.9f\n",k,v,mins[k]);
}
