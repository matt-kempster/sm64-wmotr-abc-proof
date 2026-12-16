// Replay the floor 982 deceleration grid to find actual places to join
// the prepared braking finishes. The optional angle replacement is diagnostic.
#include "../late-1042/search/motion.h"
struct Sample{
    int id=0,n;
    M m;
    double score=-1e30;
    void take(int i,int j,M p,double val){
        if(val>score){score=val;id=i;n=j;m=p;}
    }
    void print(string k){
        if(id){cout<<k<<" "<<id<<" "<<n<<" "<<score;m.print();cout<<" "<<m.s*sn(m.a)<<" "<<m.s*cs(m.a)<<"\n";}
    }
};
struct Probe{
    int q=0;
    bool contact=false;
    void step(int,float,float,float,int,float,float){q=0;}
    void touch(int i,float r,int w,float,float,float){
        if(i>0&&r==50&&w==1034&&q==i)contact=true;
        q=(w==903&&r==50?i:0);
    }
};
bool brake(M m){
    for(int i=0;i<6;i++){
        wall(m.x,m.y+60,m.z,50,0);
        wall(m.x,m.y+30,m.z,24,0);
        float h;
        int f=floorAt(m.x,m.y,m.z,h);
        if(f<1506||f>1511)return false;
        auto &t=ts[f];
        float slope=5.3f*sqrtf(t.x*t.x+t.z*t.z);
        m.s+=m.s<0?.4f:-.4f;
        m.s+=abs(int(s16(t.ang-m.a)))<0x4000?slope:-slope;
        float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
        int w=0;
        for(int q=1;q<=4;q++){
            m.x+=ts[f].y*(vx*.25f);
            m.z+=ts[f].y*(vz*.25f);
            Probe obs;
            wall(m.x,m.y+30,m.z,24,q);
            w=wall(m.x,m.y+60,m.z,50,q,obs);
            f=floorAt(m.x,m.y,m.z,h);
            if(obs.contact&&m.x>=919&&f&&m.y>h+100)return true;
            if(f<1506||f>1511||m.y>h+100)return false;
            m.y=h;
        }
        if(w){
            int d=abs(int(s16(ts[w].ang-m.a)));
            if(d<0x2aaa||d>0x5555)return false;
        }
    }
    return false;
}
int main(){
    init();
    int id,j,x,y,u,v,n,count=0,rail=0,road=0,hi=0,unchanged=0,reoriented=0;
    string name;
    M m;
    map<string,Sample> out;
    int granted=0;
    while(cin>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        count++;
        for(int k=n;k<=3795;k++){
            if(m.f==1177)rail++;
            if(m.f==1507){
                road++;
                out["peak"].take(id,k,m,abs(m.s));
                out["west"].take(id,k,m,-m.s*sn(m.a));
                if(abs(m.s)>=304)hi++;
                for(int p=0;p<2;p++){
                    double d=hypot(m.x-(p?1880.67236328125:1807.56884765625),
                                   m.z+(p?5777.86328125:5764.3681640625));
                    string tag=p?"four":"three";
                    out[tag].take(id,k,m,-d);
                    if(abs(m.s)>=304)out[tag+"304"].take(id,k,m,-d);
                }
                unchanged+=brake(m);
                M t=m;t.a=t.s>0?-14480:18288;
                reoriented+=brake(t);
                if(abs(m.s)>=304){
                    for(int a=-32768;a<32768;a+=16){
                        t.a=a;
                        if(brake(t)){
                            granted++;
                            if(granted<=5){
                                cout<<"candidate "<<id<<" "<<k<<" "<<a;
                                m.print();cout<<endl;
                            }
                        }
                    }
                }
            }
            if(frame(m)<0)break;
        }
    }
    cout<<count<<" "<<rail<<" "<<road<<" "<<hi<<" "<<unchanged<<" "<<reoriented<<" "<<granted<<endl;
    for(auto &[k,m]:out)m.print(k);
    assert(count==40854);
}
