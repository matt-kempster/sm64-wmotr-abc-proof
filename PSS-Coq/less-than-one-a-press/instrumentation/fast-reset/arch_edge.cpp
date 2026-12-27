// Local static geometry screen. Confirm each promising plan with a JP replay.
#define PSS_RORY_FLIGHT_LIBRARY
#include "rory-archive/flight.cpp"


// Refuse this candidate if any accepted static ceiling might obstruct it.
// Use floorHeight+80 as the starting height for the ceiling search.
void clearance(float x,float y,float z,float floor){
    int X=x,Z=z,above=floor+80;
    for(const auto &t:ts){
        if(t.y>=-.01f)continue;
        bool inside=true;
        for(int i=0;i<3;i++){
            auto a=t.v[i],b=t.v[(i+1)%3];
            if((a.z-Z)*(b.x-a.x)>(a.x-X)*(b.z-a.z)){inside=false;break;}
        }
        if(!inside)continue;
        float ceiling=t.floor(X,Z);
        if(above<=ceiling+78 && max(y,floor)+160>=ceiling)
            throw runtime_error("possible obstruction by ceiling "+to_string(t.id));
    }
}
bool trace=false;

// Move on a slippery surface with the first uncapped slide velocity.
// Relative input is measured from the stored slideYaw, which can be stale.
int slide(M &m, int rel, int &q) {
    auto &[x,y,z,s,a,f]=m;
    wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
    float h;
    f=floorAt(x,y,z,h);
    if(!f)return -1;
    float vx=sn(a)*s, vz=cs(a)*s;
    float old=sqrtf(vx*vx+vz*vz);
    float side=sn(rel), forward=cs(rel);
    if(forward<0)forward*=.5f+.5f*s/100.f;
    vx+=vz*side*.05f;
    vz-=vx*side*.05f;
    float len=sqrtf(vx*vx+vz*vz);
    auto &k=ts[f];
    float acc=(f>=1782?8.f:10.f)*sqrtf(k.x*k.x+k.z*k.z);
    float loss=(f>=1782?.96f:.98f)+.02f*forward;
    vx=(vx*old/len+acc*sn(k.ang))*loss;
    vz=(vz*old/len+acc*cs(k.ang))*loss;
    s=sqrtf(vx*vx+vz*vz);
    a=angle(vz,vx);
    for(q=1;q<=4;q++){
        float u=x+ts[f].y*(vx*.25f), w=z+ts[f].y*(vz*.25f);
        wall(u,y+30,w,24,q);wall(u,y+60,w,50,q);
        f=floorAt(u,y,w,h);
        if(!f)return -1;
        if(trace)clearance(u,y,w,h);
        x=u;z=w;
        if(y>h+100)return 1;
        y=h;
    }
    return 0;
}

// Independently check the proposed positions of the first flight to 868.
// The selected trajectory has no rebound or freefall before that landing.
void inspect(M m){
    int q;
    trace=true;
    int outcome=slide(m,56352,q);
    assert(outcome==1);
    cerr<<"conditional departure "<<q<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.a<<" "<<m.s<<'\n';
    Air f{m};
    int result=0;
    for(int k=1;k<=19;k++){
        auto [x,y,z,v,a,fl]=f.m;
        wall(x,y+60,z,50,0);wall(x,y+30,z,24,0);
        float dy=.25f*f.vy;
        result=f.update(-14336);
        for(int i=1;i<=4;i++){
            x+=.25f*(f.m.s*sn(f.m.a));
            z+=.25f*(f.m.s*cs(f.m.a));
            y+=dy;
            wall(x,y+150,z,50,i);
            wall(x,y+30,z,50,i);
            float h;
            int floor=floorAt(x,y,z,h);
            assert(floor);
            clearance(x,y,z,h);
            if(y<=h){y=h; break;}
        }
        assert(x==f.m.x && y==f.m.y && z==f.m.z);
    }
    assert(result==-3&&f.m.f==868);
    cerr<<"landing "<<f.m.x<<" "<<f.m.y<<" "<<f.m.z<<" "<<f.m.s<<" "<<f.m.a<<'\n';
    M off=f.m;
    outcome=slide(off,16384,q);
    assert(outcome==1);
    cerr<<"restart "<<q<<" "<<off.x<<" "<<off.y<<" "<<off.z<<" "<<off.s<<" "<<off.a<<" "<<off.f<<'\n';
    trace=false;
    // A fixed-direction sweep and a separate two-phase sweep. Stop at the
    // first change of action; do not count a void descent as a landing.
    for(int family: {0,1}){
        map<int,int> counts;
        map<int,int> contacts;
        int total=family?64*64*6:4096;
        for(int i=0;i<total;i++){
            int a=family?(i%64)*1024:i*16;
            int b=family?((i/64)%64)*1024:a;
            int split=family?4*(1+i/4096):0;
            Air next{off};
            while(next.n<55){
                int rc=next.update(next.n<split?a:b);
                if(rc){
                    ++counts[rc];
                    ++contacts[next.m.f];
                    break;
                }
            }
        }
        cerr<<"contacts";
        for(auto [k,v]:contacts)cerr<<" "<<k<<"="<<v;
        cerr<<" results";
        for(auto [k,v]:counts)cerr<<" "<<k<<"="<<v;
        cerr<<'\n';
    }
    for(int r:{-16384,0,16384}){
        Air next{off};
        int h=0;
        while(next.n<60){
            h=next.update(r);
            if(h==1){next.vy=min(37.5f,next.vy+2);continue;}
            if(h)break;
        }
        cerr<<"follow "<<r<<" "<<h<<" "<<next.n<<" "<<next.m.f<<" "<<next.m.x<<" "<<next.m.y<<" "<<next.m.z<<'\n';
    }
}


// Late release test from modeled positions after a sustained charge.
// No assertion that the action or contact history is reachable.
int bends(){
    M m;
    int site,n;
    map<int,array<int,5>> totals;
    map<int,string> records;
    map<int,float> high;
    while(cin>>site>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f){
        if(site==840 && n==365)inspect(m);
        auto &z=totals[site];
        for(int r=0;r<65536;r+=16){
            M e=m;int q;
            int outcome=slide(e,r,q);
            ++z[0];
            if(outcome!=1)continue;
            ++z[1];
            if(e.s<200)continue;
            ++z[2];
            if(e.f!=1652&&e.f!=1653)++z[3];
            bool once=false;
            for(int a=-16384;a<=16384;a+=2048){
                Air f{e};
                int h=0;
                while(f.n<76){
                    h=f.update(a);
                    if(h==1){ f.vy=min(37.5f,f.vy+2);continue; }
                    if(h)break;
                }
                if(h!=-3||f.m.s<190)continue;
                for(int rel:{0,8192,-8192,16384,-16384,32768}){
                    M end=f.m;
                    int q2;
                    if(slide(end,rel,q2)!=1||end.s<=200)continue;
                    if(!once)++z[4];
                    once=true;
                    if(end.s>high[site]){
                        ostringstream out;
                        out<<"update "<<n<<" first rel "<<r<<" launch "<<e.s<<" "<<e.a<<" over "<<e.f<<" air rel "<<a<<" age "<<f.n<<" floor "<<f.m.f<<" second rel "<<rel<<" exit "<<end.s<<" over "<<end.f;
                        high[site]=end.s;
                        records[site]=out.str();
                    }
                    break;
                }
            }
        }
    }
    for(auto &[name,row]:totals){
        cout<<name;
        for(int k:row)cout<<" "<<k;
        cout<<" "<<records[name]<<'\n';
    }
    return 0;
}

int main(int argc,char**argv){
    init();
    if(argc>1 && string(argv[1])=="bends")return bends();
    // Follow an arch departure with two steering intervals then test the first slide.
    auto rows=readall("../rory890/arch-launches");
    assert(rows.size()==996);
    int per=argc>1?atoi(argv[1]):4000;
    vector<string> reports(rows.size());
    #pragma omp parallel for schedule(dynamic,4)
    for(int id=0;id<int(rows.size());id++){
        auto &u=rows[id];
        if(u.a.m.s<250)continue;
        ostringstream log;
        mt19937 gen(15937+id);
        for(int j=0;j<per;j++){
            int t=4+gen()%14,r=23500+gen()%9000,s=9000+gen()%14000;
            if(j%2==0) {
               t=7+gen()%6;r=26700+gen()%5000;s=12800+gen()%6500;
            }
            Air f=u.a;
            int rc=0;
            while(f.n<40&&!(rc=f.update(f.n<t?r:s)));
            if(rc!=-3||f.m.s<190||f.m.f>1000)continue;
            for(int rel:{0,8192,-8192,16384,-16384,32768}){
                M end=f.m;int q;
                if(slide(end,rel,q)!=1||end.f>=1652)continue;
                log<<u.n<<' '<<u.x<<' '<<u.y<<' '<<r<<' '<<t<<' '<<s<<' '<<rel<<" "<<f.m.f<<' '<<f.n<<' '<<q<<' '<<end.f<<" "<<end.x<<' '<<end.y<<' '<<end.z<<' '<<end.s<<' '<<end.a<<'\n';
                break;
            }
        }
        reports[id]=log.str();
    }
    for(auto &v:reports)cout<<v;
}
