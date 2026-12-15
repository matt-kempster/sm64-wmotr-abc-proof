// Diagnostic: start at a controller position, allow only speed and yaw to vary.
#include "../late-1042/search/air.h"
struct Event {
    bool outer=false,pair=false,lower=false;
    int q=0;
    float x=0,z=0;
    void step(int i,float px,float,float pz,int,float,float){
        q=i; outer=false; x=px;z=pz;
    }
    void touch(int i,float r,int w,float,float,float){
        lower|=w==1190;
        if (i && r==50 && outer && w==1034) pair=true;
        outer=i && r==50 && w==903;
    }
};
float tx=918.9f,tz=-5600.32f;
struct Line {int k,b;float vx,vz,ux,uz,s,px,pz;};
vector<Line> lines;
void prepare(bool later){
    auto &w=ts[1190];
    for(int a=-14688;a<=-13104;a+=16)for(int i:{0,15}){
        int b=s16(2*w.ang-a-i);
        float vx=sn(a),vz=cs(a),ux=-sn(b),uz=-cs(b);
        float length=(tx*w.x+tz*w.z+w.o-50)/(vx*w.x+vz*w.z);
        for(int k=later?14:11;k<=(later?15:13);k++){
            float s=length*4/k/.986f+(k+3)/8.f;
            if(s<(later?245:306) || s>369)continue;
            lines.push_back({k,b,vx,vz,ux,uz,s,tx-length*vx,tz-length*vz});
        }
    }
}
void solve(int index,int n,M start,int lead=1){
    auto &w=ts[1190];
    for(auto &l:lines){
        float s=l.s;
        float len=lead==3 ? 3*(s+1)*.987f : s*.99f;
        float dx=start.x+len*l.ux-l.px,dz=start.z+len*l.uz-l.pz;
        if(fabsf(dx*w.z-dz*w.x)>8 || dx*w.x+dz*w.z>10)continue;
        for(int trial=0;trial<6;trial++){
            M from=start;
            from.s=-s-lead;from.a=l.b;
            Event turn;
            M m=from;
            if(lead==3 && (frame(m)||frame(m)))break;
            int u=frame(m,turn);
            if(u!=1190 && u!=1189)break;
            M out=m;
            int k=0;
            Event e;
            bool ok=false;
            for(int i=0;i<(l.k+3)/4;i++){
                e=Event();
                int w=frame(m,e);
                k+=e.q;
                if(w==-1&&e.pair&&m.x>=919 && k==l.k)ok=true;
                if(w)break;
            }
            if(ok){
                for(int i=0;i<32;i++){
                    M land=m;
                    if(air(land,i*2048,0)>0 && land.f==1033){
                        printf("%d %d %d %d %d %d",index,n,u,turn.lower,l.k,i);
                        start.print();from.print();out.print();m.print();land.print();puts("");
                        return;
                    }
                }
            }
            // Estimate unpushed endpoint along the departure, including
            // changes of floor grade. Correct speed using the X error.
            float p=out.x,r=out.z;
            for(int i=0;i<l.k;i++){
                M q{p,0,r,0,0,0};
                if(!road(q))q.f=1510;
                p+=(s-1-i/4)*l.vx*ts[q.f].y/4;
                r+=(s-1-i/4)*l.vz*ts[q.f].y/4;
            }
            if(abs(r-tz)>12 || abs(p-tx)>12)break;
            float denom=l.vx*l.k*.986f/4+w.z*(l.ux*w.z-l.uz*w.x)*(lead==3?2.96f:.99f);
            s+=(tx-p)/denom;
        }
    }
}
int main(int argc,char **argv){
    string mode=argc>1?argv[1]:"direct";
    if(mode!="direct" && mode!="later" && mode!="prior")return 1;
    init();prepare(mode=="later");
    int k,j,x,y,u,v,n;
    string name;
    M m;
    if(mode=="prior"){
        string line;
        int w,t;
        while(getline(cin,line)){
            istringstream r(line);
            r>>k>>n>>w>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            if(w==1041 || w==1042 || w==1037)solve(k,n,m,3);
        }
        return 0;
    }
    while(cin>>k>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        for(int t=n+1;t<=3750;t++){
            if(m.x>=1450 && m.x<=1810 && m.z>=-5900 && m.z<=-5370 && m.s<0 && m.s<=-246)
                solve(k,t-1,m);
            if(frame(m)<0)break;
        }
    }
}
