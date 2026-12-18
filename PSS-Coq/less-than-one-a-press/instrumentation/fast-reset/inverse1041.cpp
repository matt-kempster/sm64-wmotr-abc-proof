// Fixed-time preimages of the 1189 exit. See inverse1041.md.
#include "pair1198.h"
constexpr float speed = 315.6427001953125f;
constexpr int yaw = -14322;
struct Push : Pair {
    int mask=0;
    bool overlap=false;
    void touch(int q,float r,int id,float x,float z,float y){
        if(!q)overlap=true;
        Pair::touch(q,r,id,x,z,y);
        if(q && (id==1189||id==1041||id==1045)) mask |= 1<<(q-1);
    }
};

bool ground(M &m) {
    m.f=floorAt(m.x,-1000,m.z,m.y);
    return m.f && m.y>=-3000 && m.y<=-1750;
}

bool pairedDrop(M m,M &drop){
    for(int t=1;t<=4;t++){
        Pair obs;
        int u=frame(m,obs);
        if(t<4 && u!=0) return false;
        if(t==4 && (u!=-1||!obs.pair||m.x<919))return false;
    }
    drop=m;return true;
}

double err(M m){return hypot(m.x-1903.3,m.z+5795.4);}
void emit(ostream &out,M m){
    out<<' '<<m.x<<' '<<m.y<<' '<<m.z<<' '<<m.s<<' '<<m.a<<' '<<m.f;
}

struct Sample {
    M start,turn,approach,exit,drop;
    int first,last;
    bool hit;
    void show(ostream &out,int d)const{
        out<<d<<' '<<first<<' '<<last<<' '<<hit<<' '<<err(exit);
        for(auto p:{start,turn,approach,exit,drop})emit(out,p);
        out<<'\n';
    }
};

struct GridStats {
    int initial=0,other=0,wall1045=0;
    int qs[4]{};
    double spread=0,after=0;
    vector<Sample> clear;
    void record(Sample p,int d,bool overlap,int u){
        wall1045+=u==1045;
        if(overlap){initial++;return;}
        assert(d?p.first:p.last);
        int q=__builtin_ctz(d?p.first:p.last);
        qs[q]++;
        if(p.start.f==1512||p.start.f==1507)other++;
        for(auto r:clear){
            spread=max(spread,hypot(double(p.start.x-r.start.x),double(p.start.z-r.start.z)));
            M a=d?p.turn:p.exit,b=d?r.turn:r.exit;
            after=max(after,hypot(double(a.x-b.x),double(a.z-b.z)));
        }
        clear.push_back(p);
    }
    void report(int d)const{
        if(clear.empty())return;
        cout<<"  overlap "<<initial<<" clear "<<clear.size()<<" other floor "<<other
            <<" via 1045 "<<wall1045<<" max separation "<<spread<<" after "<<after<<" Q";
        for(int q:qs)cout<<' '<<q;
        cout<<endl;
        const auto &wall=ts[d?1041:1189];
        double minT=1e9,maxT=-1e9,near=1e9;
        for(auto &p:clear){
            double t=double(wall.z)*p.start.x-double(wall.x)*p.start.z;
            minT=min(minT,t);maxT=max(maxT,t);near=min(near,err(p.exit));
        }
        cout<<"  tangent "<<minT<<".."<<maxT<<" width "<<maxT-minT<<" nearest exit "<<near<<endl;
        cout<<"  yaw offsets ";
        for(int a=-256;a<=256;a++){
            int count=0;
            for(const auto &p:clear){
                M m=p.start,drop;
                m.a+=a;
                if(d&&(frame(m)!=1041||frame(m)!=0||frame(m)!=0))continue;
                if(frame(m)!=1189||err(m)>0.5||!pairedDrop(m,drop))continue;
                assert(m.a==(d?yaw+a:yaw-a));
                count++;
            }
            if(count)cout<<a<<":"<<count<<" ";
        }
        cout<<endl;
    }
};

// d counts the movements from the completed 1041 (or coplanar 1045)
// turn to the completed 1189 turn. d=0 omits the preceding turn.
void gridScan(ostream &out,int d,int lo,int hi,int front,int back){
    GridStats stats;
    int trials=0,orders=0,close=0,hits=0,both=0;
    for(int x=lo;x<=hi;x++)
    for(int z=front;z<=back;z++){
        M m{float(x),0,float(z),d?speed+1+d:-(speed+1),d?-20696:-7328,0};
        if(!ground(m))continue;
        trials++;
        Sample p{};p.start=m;
        bool overlap=false;
        int u=0;
        if(d){
            Push obs;
            u=frame(m,obs);
            if(u!=1041&&u!=1045)continue;
            overlap=obs.overlap;
            p.first=obs.mask;
            p.turn=m;
            int t=1;
            while(t<d&&frame(m)==0)t++;
            if(t!=d)continue;
        }
        Push obs;
        p.approach=m;
        if(frame(m,obs)!=1189)continue;
        p.last=obs.mask;
        assert(m.a==yaw&&m.s==speed);
        p.exit=m;orders++;
        bool near=err(m)<=0.5;
        p.hit=pairedDrop(m,p.drop);
        close+=near;hits+=p.hit;both+=near&&p.hit;
        if(p.hit)stats.record(p,d,d?overlap:obs.overlap,u);
        if(near||p.hit)p.show(out,d);
    }
    cout<<"gap "<<d<<" grid "<<trials<<" orders "<<orders<<" near "<<close<<" drops "<<hits<<" both "<<both<<endl;
    stats.report(d);
}

// Search radius-50 departures before 1041 or before 1189. The final yaw
// fixes the incoming heading by reflection. Stops just enumerate possible
// starting poses. They do not prove that the earlier turn can actually occur.
void previous(bool via){
    const int target=via?1041:1189, h=via?-20696:-7328, maxgap=10;
    const float v=via?speed+3:speed;
    int chosen=0;
    for(auto &w:ts){
        if(!w.id||w.y!=0||w.high<-3000||w.low>-1750)continue;
        const int delta=abs(int(s16(w.ang-h)));
        if(via?delta>=10922:delta<=21845)continue;
        int lo=9000,hi=-9000,xlo=9000,xhi=-9000,zlo=9000,zhi=-9000;
        for(auto p:w.v){
            int t=w.proj?p.z:p.x;
            lo=min(lo,t);hi=max(hi,t);
            xlo=min(xlo,p.x);xhi=max(xhi,p.x);
            zlo=min(zlo,p.z);zhi=max(zhi,p.z);
        }
        if(xhi<-3200||xlo>6200||zhi<-8000||zlo>0)continue;
        chosen++;
        map<int,vector<M>> direct;
        int n=0,orders=0;
        double best=1e9;
        for(int i=(lo-50)*8;i<=(hi+50)*8;i++){
            float t=i/8.f;
            float x=w.proj?(50-w.o-w.z*t)/w.x:t;
            float z=w.proj?t:(50-w.o-w.x*t)/w.z;
            M start{x,0,z,0,h,0};
            if(!ground(start))continue;
            n++;
            for(int gap=1;gap<=maxgap;gap++){
                start.s=(via?1:-1)*(v+gap);
                M m=start,drop{};
                bool ok=true;
                for(int k=1;k<=gap;k++){
                    if(frame(m)!=(k==gap?target:0)){ok=false;break;}
                }
                if(!ok)continue;
                if(via)for(int k=1;k<=3;k++){
                    if(frame(m)!=(k==3?1189:0)){ok=false;break;}
                }
                if(!ok)continue;
                orders++;best=min(best,err(m));
                assert(m.a==yaw&&m.s==speed);
                if(err(m)<=0.5&&pairedDrop(m,drop))direct[gap].push_back(start);
            }
        }
        if(!orders)continue;
        cout<<"predecessor "<<w.id<<" to "<<target<<" count "<<n<<" orders "<<orders<<" nearest "<<best<<endl;
        for(auto &r:direct){
            cout<<"  gap "<<r.first<<" hits "<<r.second.size()<<" incoming "<<s16(2*w.ang-h)<<" extrema";
            emit(cout,r.second.front());emit(cout,r.second.back());cout<<endl;
        }
    }
    cout<<"offset walls "<<chosen<<endl;
}

// Sample the actual 1189 departure plane by successive binary32 Z values
// around the rounded target. X is solved separately per Z and rounded.
void arc(){
    auto &w=ts[1189];
    M low{},high{};
    int tested=0,hits=0,groups=0;
    bool prev=false;
    for(int i=-5796*2048-1024;i<=-5794*2048-1024;i++){
        float z=i/2048.f;
        float x=(50-w.o-w.z*z)/w.x;
        M m{x,0,z,speed,yaw,0},drop;
        if(!ground(m))continue;
        tested++;
        bool good=pairedDrop(m,drop);
        if(good){
            if(!prev)groups++;
            if(!hits)low=m;
            high=m;
            hits++;
        }
        prev=good;
    }
    cout<<"1189 plane "<<tested<<" hits "<<hits<<" groups "<<groups<<" extrema";
    emit(cout,low);emit(cout,high);cout<<endl;
}

int main(int argc,char**argv){
    assert(argc==2);
    init();
    cout<<setprecision(10);
    ofstream out(argv[1]);assert(out);out<<setprecision(9);
    gridScan(out,0,1300,2400,-6400,-5000);
    for(int d=1;d<=7;d++)gridScan(out,d,950,2100,-5600,-4300);
    out.close();assert(out);
    arc();previous(true);previous(false);
}
