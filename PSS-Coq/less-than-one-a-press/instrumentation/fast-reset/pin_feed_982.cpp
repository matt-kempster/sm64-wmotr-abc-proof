// Forward reachability of the shifted 1541 landing from floor 982.
// Reuse the existing interval contact checks, retaining unresolved rows.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main pin_after_drop_standalone
#include "pin_after_drop.cpp"
#undef main
#define main pin_input_standalone
#include "rory_approach.cpp"
#undef main
#pragma GCC diagnostic pop

constexpr float target=291.015625f, lower=288.390625f;
constexpr int yaw=-23572;
struct Drop{M m;int t;string label;};
int travelTime(float y){
    float vy=0;
    int n=0;
    while(y>=-2024){
        for(int q=0;q<4;q++)y+=vy*.25f;
        vy=max(-75.f,vy-4);n++;
    }
    return n;
}
float upper(M m,bool side){
    int count=travelTime(m.y);
    float v=max(48.f,m.s);
    for(int n=1;n<count;n++)v=v-.35f+1.5f-1;
    // Grant 0.48 for the last forward boost when sideways speed >= 9.5.
    // 0.95^2 + 0.32^2 > 1.0001.
    return v-.35f+(side?.48f:1.5f)-1;
}
// Group similar first drops at *identical* Y. Every component hull
// includes all its rows. The update may choose any speed and stick
// independently at every step within the bounds below.
void extend(Range& r,float p){r.lo=min(r.lo,p);r.hi=max(r.hi,p);}
Range product(Range a,Range b){
    Range r=a.times(b.lo),q=a.times(b.hi);
    extend(r,q.lo);extend(r,q.hi);return r;
}
struct Group{
    Range x{0},z=x,v=x,sx=x,sz=x,tx=x,tz=x;
    vector<M> rows;
    void add(M m){
        if(rows.empty()){
            x=m.x;z=m.z;v=m.s;sx=sn(m.a);sz=cs(m.a);tx=sn(m.a+16384);tz=cs(m.a+16384);
        }
        extend(x,m.x);extend(z,m.z);extend(v,m.s);
        extend(sx,sn(m.a));extend(sz,cs(m.a));
        extend(tx,sn(m.a+16384));extend(tz,cs(m.a+16384));
        rows.push_back(m);
    }
    // In the separate heading/sign test, enclose glancing corrections.
    // The two queries use distinct positions; within each query, every
    // wall tests its original point and each qualifying push may be zero.
    int probe(Box &p,float y,int radius,bool push)const{
        if(!push)return sweep(p,y,radius);
        if(!p.x.bounded()||!p.z.bounded())return -1;
        assert(rows.size()==1);
        Box before=p;
        for(auto t:walls)if(candidate(*t,before,y,radius)){
            if(t->x>0||abs(int(s16(t->ang-rows[0].a)))>24576)return t->id;
            p.x=p.x.plus(Range(0,2*radius).times(t->x));
            p.z=p.z.plus(Range(0,2*radius).times(t->z));
        }
        return 0;
    }
    Flight bound(bool push=false)const{
        Flight r;
        Box &p=r.p;p={x,z,rows[0].y};
        Range speed=v,side(-10,10);
        float vy=0;
        do{
            if((r.outcome=probe(p,p.y+60,50,push)))return r;
            if((r.outcome=probe(p,p.y+30,24,push)))return r;
            speed=speed.plus(-.35f).plus({-1.5f,1.5f}).plus(-1);
            assert(speed.lo>32);
            Range dx=product(speed,sx).plus(product(side,tx));
            Range dz=product(speed,sz).plus(product(side,tz));
            r.minup=min(r.minup,dz.lo);
            r.minout=min(r.minout,x.lo<1850?-dx.hi:dx.lo);
            for(int q=0;q<4;q++){
                r.q++;
                p.x=p.x.plus(dx.times(.25f));p.z=p.z.plus(dz.times(.25f));p.y+=vy*.25f;
                if((r.outcome=probe(p,p.y+150,50,push)))return r;
                if((r.outcome=probe(p,p.y+30,50,push)))return r;
                if((r.outcome=land(p)))return r;
                if(p.y< -2024)return r;
            }
            vy=max(-75.f,vy-4);
        }while(p.y>=-2024);
        return r;
    }
};
struct Bank{
    int all=0,eligible=0,close=0;
    int unresolved=0,strict=0,down=0,potential=0;
    float lo=0,hi=0,neg=-1e9,minV=1e9,maxY=-1e9;
    int qa=0,closest=65536;
    map<int,int> issue,faces;
    map<tuple<float,int,int,int>,Group> groups;
    float out=1e9,minZ=1e9,minC=1e9;
    Drop near{};
    void check(Drop d){
        auto &m=d.m;
        all++;
        if(m.y< -2024)return;
        eligible++;
        if(m.s<290){lo=max(lo,upper(m,false));hi=max(hi,upper(m,true));}
        int n=travelTime(m.y);
        if(m.s<0){
            neg=max(neg,15+3.851f*n-abs(m.s));
            assert(m.s+15+3.851f*n<0);
            return;
        }
        if(upper(m,false)<lower)return;
        potential++;
        if(upper(m,true)>=target)strict++;
        int diff=abs(int(s16(m.a-yaw)));
        if(diff<closest){near=d;closest=diff;}
        down+=cs(m.a)<0;
        maxY=max(maxY,m.y);
        if(m.a>=-23600&&m.a<=-23569)close++;
        faces[m.a]++;
        assert(n<=20);
        minZ=min(minZ,m.z);minC=min(minC,cs(m.a));
        groups[{m.y,int(m.x/8),int(m.z/8),m.a/256}].add(m);
    }
    void count(const Flight&f,int n){
        issue[f.outcome]+=n;
        minV=min(minV,f.minup);
        out=min(out,f.minout);qa=max(qa,f.q);
        if(f.outcome)unresolved+=n;
    }
    void show(string name){
        int retry=0;
        for(auto &p:groups){
            Group& g=p.second;
            Flight f=g.bound();
            if(!f.outcome)count(f,g.rows.size());
            else for(auto m:g.rows){retry++;count(flight(m,false),1);}
        }
        cout<<"groups "<<groups.size()<<" retry "<<retry<<" minZ "<<minZ<<" minC "<<minC<<" minOut "<<out<<" negative upper "<<neg<<endl;
        cout<<name<<" all "<<all<<" eligible "<<eligible<<" sub290 plain "<<lo<<" with-side "<<hi<<" positive potential "<<potential<<" strict "<<strict<<" angle hits "<<close<<" downhill "<<down<<" maxY "<<maxY<<" minV "<<minV<<" maxQ "<<qa<<" unresolved "<<unresolved<<endl;
        assert(unresolved==0&&down==0&&close==0&&minV>196&&minZ>-2748&&hi<290.58f);
        cout<<"contacts";for(auto p:issue)cout<<" "<<p.first<<":"<<p.second;
        cout<<" yaw "<<faces.size()<<" closest "<<closest<<" "<<near.label<<" t"<<near.t;near.m.print();puts("");
    }
};
void archive(){
    Bank bank,walk;
    auto starts=readStarts();
    for(const auto&r:starts){
        M m=r.m;
        for(int t=r.t+1;t<=3795&&abs(m.s)>=240;t++){
            int step=frame(m);
            if(step>=0)continue;
            if(step==-1)bank.check({m,t,r.src+"/"+to_string(r.id)});
            break;
        }
    }
    bank.show("return");
    assert(starts.size()==402571&&bank.all==217819);
    ifstream in("../rory-approach/drops");
    int b,i,t,f,w;
    float x,z;
    M m;
    while(in>>b>>i>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>f>>w>>x>>z)
        walk.check({m,t,to_string(b)+"/"+to_string(i)});
    walk.show("walk");
    assert(in.eof()&&walk.all==359797);
}
void six(){
    Bank b;
    int bank,i,k,t,f,w,v,q,r,s;
    M m;
    // Earlier turn-drop1191 -- high-lip survey. Retains all first drops
    // above -3400 at speed magnitude >=270 up to and including 3750.
    ifstream input("../high-lip/drops");
    while(input>>bank>>i>>k>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>f>>w>>v>>q>>r>>s)
        b.check({m,t,to_string(bank)+"/"+to_string(i)+"/"+to_string(k)});
    b.show("six");assert(input.eof()&&b.all==3791864);
}
// Allow exactly one replacement of facing before a ground update,
// holding the position, action and speed magnitude fixed. This is a superset
// of the ordinary deceleration choices at that update, not a new input.
struct Turns{
    int tries=0,stop=0,air=0,high=0,fast=0,band=0,front=0,contact=0,ground=0;
    int gap=65536,wide=0,sw=0;
    Drop nearest{};
    void run(M m,int t,int end){
        tries++;
        for(;t<=3795&&abs(m.s)>=280;t++){
            int w=frame(m);
            bool match=m.s>0&&m.a>=-23600&&m.a<=-23569;
            if(w>=0){
                if(match&&m.s>=290.578125f&&m.s<=291.390625f&&
                   m.x>=1489&&m.x<=1512&&m.z>=-2788&&m.z<=-2765)ground++;
                continue;
            }
            if(w!=-1){stop++;return;}
            air++;
            if(m.y< -2024)return;
            high++;
            if(match&&upper(m,false)>=lower)wide++;
            if(upper(m,true)<290.578125f)return;
            fast++;
            sw+=sn(m.a)<0&&cs(m.a)<0;
            int diff=abs(int(s16(m.a-yaw)));
            if(diff<gap){gap=diff;nearest={m,t,""};}
            if(!match)return;
            band++;
            if(m.x<1489)front++;
            if(travelTime(m.y)>20){contact++;return;}
            Group g; g.add(m);
            auto f=g.bound(true);
            if(!f.outcome)assert(f.minout>0&&m.x<1489);
            if(f.outcome){
                if(!contact){cout<<"unresolved t"<<t<<" end "<<end<<" quarter "<<f.q<<" id "<<f.outcome; m.print();cout<<endl;}
                contact++;
            }
            return;
        }
    }
};
// Vary a single earlier update, including both new velocity intervals.
// A turn is supplied for this exclusion test. It need not be obtainable.
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
// Full ground poll for this extended pass. act_decelerating uses
// the class at the START of the step. A later contact on the finish
// platform does not determine whether Mario reflects or stops.
// Zero is a speed stop, -1 an airborne departure, -2 missing initial
// support, +1 continued deceleration.
int coast(M &m){
    wall(m.x,m.y+60,m.z,50,0);wall(m.x,m.y+30,m.z,24,0);
    float h;int f=floorAt(m.x,m.y,m.z,h);
    if(!f)return -2;
    const bool reflect=f<1782;
    m.s+=m.s<0?1.f:-1.f;
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
    int u=0;bool blocked=false;
    for(int q=1;q<=4;q++){
        float x=m.x+ts[f].y*(vx*.25f),z=m.z+ts[f].y*(vz*.25f);
        wall(x,m.y+30,z,24,q);u=wall(x,m.y+60,z,50,q);
        f=floorAt(x,m.y,z,h);
        bool fall=f&&m.y>h+100.f;
        if(!f||(fall?m.y:h)+160.f>=ceiling(x,z,h)){blocked=true;break;}
        m.x=x;m.z=z;m.f=f;
        if(fall)return -1;
        m.y=h;
    }
    int d=u?abs(int(s16(ts[u].ang-m.a))):0;
    if(blocked||(u&&(d<0x2AAA||d>0x5555))){
        if(!reflect){m.s=0;return 0;}
        if(u)m.a=s16(2*ts[u].ang-m.a);
        m.s=-m.s;
    }
    return 1;
}
struct Earlier{
    int tries=0,stop=0,ground=0,drops=0,heading=0,west=0,open=0,neg=0;
    int zeros=0,direct=0;
    M example{};
    void run(M m,int t){
        tries++;
        for(;t<=3795&&abs(m.s)>=270;t++){
            int w=coast(m);
            if(w==0){zeros++;return;}
            bool lateral=m.a>=-23600&&m.a<=-23505;
            bool aligned=m.a>=-23248&&m.a<=-23201;
            if(w>=0){
                if(((lateral&&m.s>=lower&&m.s<=291.5f)||
                    (aligned&&m.s>=290.5f&&m.s<=292.f))&&m.x>=1489&&m.x<=1512&&
                     m.z>=-2788&&m.z<=-2765)ground++;
                continue;
            }
            if(w!=-1){stop++;return;}
            drops++;
            if(m.y>=-4424&&m.y< -4370){
                float dx=m.x+6385,dz=m.z-5770;
                if(sqrtf(dx*dx+dz*dz)<117)direct++;
            }
            if(m.y< -2024||!(lateral||aligned))return;
            if(m.s<0){neg++;return;}
            if(upper(m,false)<(lateral?lower:290.5f))return;
            heading++;
            if(m.x<1489)west++;
            if(travelTime(m.y)<=20){
                Group g;g.add(m);auto r=g.bound(true);
                if(!r.outcome)return;
            }
            open++;example=m;return;
        }
    }
};
void turns(bool flip,bool early=false){
    // The four fastest JP checks behind pinReturn.pads. Seed IDs are
    // read from the existing walking bank before simulating the suffix.
    int checked=0;
    for(auto [id,key,end,expected]:vector<array<int,4>>{
        {1568,28677,3691,29392},{2,11776,3686,-4196},{8775,29184,3691,24790},{0,25077,3688,7978}}){
        M m{};int t,idx;
        if(id){
            ifstream in("../sweep1184/seeds");int cam;
            while(in>>idx>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f>>cam)if(idx==id)break;
            assert(in&&idx==id);
            ifstream s("../joint3603/angles");Stick p;
            while(s>>p.a>>p.x>>p.y)if((p.x+128)*256+p.y+128==key)break;
            assert(s);
            m.a=s16(m.a+clamp(int(s16(p.a+cam-m.a)),-2048,2048));
            m.s=(m.s+1.1f)-1;
            Track z;int w=frame(m,z);t++;
            assert((w==0||w==-3)&&ts[m.f].y>=.9998477f);
            if(w==-3&&abs(int(s16(ts[z.last].ang-m.a)))<0x71c8)m.a=s16(ts[z.last].ang+32768);
        }else{
            ifstream in("../bend1200/bank");int batch;
            while(in>>batch>>idx>>t>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)if(idx==key)break;
            assert(in&&idx==key&&batch==0);
        }
        Turns stats;
        vector<pair<M,int>> starts;
        for(;t<end;){
            t++;
            if(early)starts.emplace_back(m,t);
            else if(t>end-12){
                for(int j=-32768;j<=32767;j++){
                    M test=m;test.a=j;
                    if(flip)test.s=-test.s;
                    stats.run(test,t,end);
                }
            }
            int step=frame(m);
            assert((t==end?step==-1:step>=0));
        }
        assert(m.a==expected);
        if(early){
            vector<Earlier> res(starts.size());
            #pragma omp parallel for schedule(dynamic,1) num_threads(4)
            for(int n=0;n<int(starts.size());n++){
                auto [initial,t0]=starts[n];
                if(flip)initial.s=-initial.s;
                for(int a=-32768;a<=32767;a++){
                    initial.a=a;
                    res[n].run(initial,t0);
                }
            }
            Earlier all;
            for(int n=0;n<int(res.size());n++){
                auto &r=res[n];
                all.zeros+=r.zeros;all.direct+=r.direct;
                all.tries+=r.tries;all.stop+=r.stop;all.ground+=r.ground;
                all.drops+=r.drops;all.heading+=r.heading;all.west+=r.west;
                all.open+=r.open;all.neg+=r.neg;
                if(r.open||r.ground){
                    printf("inspect %d unresolved %d ground %d",starts[n].second,r.open,r.ground);
                    r.example.print();puts("");
                }
            }
            printf("prefix %d flip %d t%d..%d tries %d unsupported %d ground %d drops %d heading %d west %d open %d neg %d zeros %d direct %d\n",
                   id,flip,starts.front().second,end,all.tries,all.stop,all.ground,all.drops,
                   all.heading,all.west,all.open,all.neg,all.zeros,all.direct);
            fflush(stdout);checked++;continue;
        }
        assert(stats.tries==12*65536&&stats.stop==0&&stats.ground==0);
        assert(stats.contact==0&&stats.front==stats.band&&stats.wide==stats.band);
        checked++;
        cout<<"prefix "<<id<<" t"<<t;m.print();
        cout<<" varied "<<stats.tries<<" unsupported "<<stats.stop<<" drops "<<stats.air<<" high "<<stats.high
            <<" potential "<<stats.fast<<" facing "<<stats.band<<" past "<<stats.front
            <<" unresolved "<<stats.contact<<" wide "<<stats.wide<<" ground "<<stats.ground
            <<" southwest "<<stats.sw<<" missing "<<stats.gap<<" nearest t"<<stats.nearest.t;
        stats.nearest.m.print();cout<<endl;
    }
    assert(checked==4);
}
int main(int argc,char**argv){
    setup();
    for(int d=0;d<65536;d+=16){
        float s=sn(d),c=cs(d);
        assert(s*s+c*c<1.00009f);
    }
    cout<<setprecision(11);
    if(argc==2&&string(argv[1])=="turns")turns(false);
    else if(argc==2&&string(argv[1])=="flip")turns(true);
    else if(argc==2&&string(argv[1])=="six")six();
    else if(argc==2&&string(argv[1])=="earlier"){indexCeilings();turns(false,true);turns(true,true);}
    else if(argc>1)return 1;
    else archive();
}
