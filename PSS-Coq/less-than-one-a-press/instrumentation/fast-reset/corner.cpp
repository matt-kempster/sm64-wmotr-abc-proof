// Follow the 1129/1136 edge cases from corridor.cpp for one air update.
// Continue past a lower contact on 943 only if its push rules out grabbing
// the ledge. Stop at other walls or a landing. No later air,
// ledge, action change, ceiling, wind or dynamic object is modeled.
#include "../late-1042/search/motion.h"

int first(M m,int dir,float& largestX,float& largestZ,float& endX,float& endZ){
    bool outer=false;
    wall(m.x,m.y+60,m.z,50,0);
    wall(m.x,m.y+30,m.z,24,0);
    m.s+=m.s<0?.35f:-.35f;
    float side=0;
    if(dir>=0) {
        m.s+=cs(dir)*1.5f;
        side=sn(dir)*10.f;
    }
    m.s+=m.s<0?2.f:-1.f;
    float dx=m.s*sn(m.a)+side*sn(m.a+16384);
    float dz=m.s*cs(m.a)+side*cs(m.a+16384);
    largestX=max(largestX,dx);largestZ=max(largestZ,dz);
    for(int q=1;q<=4;q++){
        m.x+=dx*.25f;
        m.z+=dz*.25f;
        float x=m.x,z=m.z;
        int u=wall(m.x,m.y+150,m.z,50,q);
        int l=wall(m.x,m.y+30,m.z,50,q);
        float height;
        int f=floorAt(m.x,m.y,m.z,height);
        if(!f)return -1;
        if(m.y<=height)return -2;
        if(u)return u;
        if(l) {
            if(l!=943)return l;
            if((m.x-x)*dx+(m.z-z)*dz<=0)return -3;
            outer=true;
        }
    }
    endX=max(endX,m.x);endZ=max(endZ,m.z);
    return outer ? 1 : 0;
}

// Separate diagnostic for delaying C-up one update. Supply the last
// walking displacement on the flat using a known speed and a variable
// heading. Keep its heading even at a wall, then model deceleration.
// No controller access or successful action transition is presumed.
struct Bend {
    bool hit=false;
    void step(int,float,float,float,int,float,float){}
    void touch(int,float,int id,float,float,float) {
        hit |= id==1135 || id==1136 || id==1139;
    }
};
void delayed(){
    int crosses=0,drops=0,closest=-32768;
    for(int x=-7260;x<=-6750;x++){
        for(int yaw=-10240;yaw<=-7800;yaw+=4){
            // frame takes one unit before movement, giving -361.783844.
            M m{float(x),-4587,4168,-362.783843994140625f,yaw,1790};
            int w=frame(m);
            if((w<0 && w!=-3) || m.z<4067 || m.a!=yaw)continue;
            if(frame(m)<0 || m.z>4067 || m.x< -6869 || m.x> -5845 || m.y<=-4600)continue;
            crosses++;
            for(int j=3629;j<=3705;j++){
                Bend obs;
                int result=frame(m,obs);
                if(obs.hit)break;
                if(result==-1 && m.x< -6200 && m.z< -3750) {
                    drops++;
                    closest=max(closest,yaw);
                }
                if(result<0 || m.z<=-4473) break;
            }
        }
    }
    cout<<"delayed geometry only "<<crosses<<" crossings "<<drops
        <<" falls near 1136, least negative initial yaw "<<closest<<'\n';
}

int main(){
    init();
    delayed();
    ifstream in("corridor-air.txt");
    map<int,int> faces,results;
    set<int> yaws;
    float largestX=-1e5f,largestZ=-1e5f;
    float endX=-1e5f,endZ=-1e5f;
    int i,a,n,f,earliest=99,latest=0,closest=32768,total=0;
    M m;
    float xmin=1e4f,xmax=-1e4f,zmin=xmin,zmax=xmax;
    while(in>>i>>a>>n>>m.s>>m.a>>m.x>>m.y>>m.z>>f>>m.f){
        assert(m.f==1653 && m.s*sn(m.a)<0 && m.s*cs(m.a)<0);
        yaws.insert(a);
        earliest=min(n,earliest);latest=max(n,latest);
        closest=min(abs(a),closest);
        xmin=min(xmin,m.x);xmax=max(xmax,m.x);
        zmin=min(zmin,m.z);zmax=max(zmax,m.z);
        faces[f]++;total++;
        results[first(m,-1,largestX,largestZ,endX,endZ)]++;
        for(int k=0;k<4096;k++)
            results[first(m,16*k,largestX,largestZ,endX,endZ)]++;
    }
    assert(in.eof() && total==1787);
    cout<<setprecision(12)<<"starts "<<total<<" yaw count "<<yaws.size()
        <<" min magnitude "<<closest<<" times "<<earliest<<" to "<<latest
        <<" X "<<xmin<<" to "<<xmax<<" Z "<<zmin<<" to "<<zmax<<'\n';
    for(auto [face,count]:faces) cout<<"previous update floor "<<face<<" count "<<count<<'\n';
    for(auto [code,count]:results) cout<<"air probe result "<<code<<" count "<<count<<'\n';
    cout<<"maximum completed X "<<endX<<" Z "<<endZ<<'\n';
    cout<<"maximum first air velocity X "<<largestX<<" Z "<<largestZ<<'\n';
}
