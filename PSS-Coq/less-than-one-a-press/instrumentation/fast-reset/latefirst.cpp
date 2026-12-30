// From supplied earlier rebounds or a single supplied grounded butt slide.
// For airborne movement, full stick relative to Mario's facing.
// On the ground directions are relative to stored slide yaw. Geometry only.
#define PSS_LATE1541_LIBRARY
#include "late1541.cpp"
namespace early {
struct Start {
    int id; M m;
    int t;float vy;M start{};int air=0;
};
vector<Start> delayed(string dir,string log){
    auto rows=late::centers(dir,log.c_str());
    ifstream in(dir+"/late1541.csv");string line;
    assert(getline(in,line));
    map<int,float> lo;
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream ss(line);
        int id,f,age,q;float drop,up;
        assert(ss>>id>>f>>age>>q>>drop>>up);
        if(lo.count(id))lo[id]=min(lo[id],up);else lo[id]=up;
    }
    assert(lo.size()==25);
    vector<Start> out;
    for(auto [id,v]:lo){
        auto g=rows.at(id-1);
        M m{g.x,ts[g.f].floor(g.x,g.z),g.z,g.s,g.a,g.f};
        float h;assert(floorAt(m.x,m.y,m.z,h)==g.f);
        for(float u=v;u<37.5f;u+=3.f)out.push_back({id,m,g.age,u});
        out.push_back({id,m,g.age,37.5f});
    }
    return out;
}
vector<Start> grounded(){
    vector<Start> out;
    long n=0,off=0;
    for(int id:{1548,1549,1550,1552,1553,1597,1599,1601,1602,1606,1612,1614,1615,1619}){
        for(auto [x,z]:samples(ts[id],2)){
            Entry p{};if(!startPoint(id,x,z,p))continue;
            for(float v:{291.f,300.f,310.f,330.f,350.f,376.f})
            for(int a=24576;a<=43008;a+=256){
                p.input.a=s16(a);p.input.s=v;
                auto m=slide303(p.input,0,1.f);
                ++n;Exit e{};Contacts c{};
                if(m.s<281.3526f||!roll(p,m,c,e))continue;
                ++off;
                for(int d:{0,8192,-8192,16384,-16384}){
                    Air air{e.end};
                    for(int j=1;j<=16;j++){
                        int u=air.test(d);
                        if(u==1)continue;
                        if(u==2&&air.m.s>=281){
                            out.push_back({id,air.m,air.t,air.vy,p.input,d});
                        }
                        break;
                    }
                }
            }
        }
    }
    cerr<<"grounded "<<n<<" launched "<<off<<" bouncing "<<out.size()<<endl;
    return out;
}
struct Record{
    int d,split,e;
    Air land{};
    int stick=0;
    Exit rel{};
};
struct Count{
    int tried=0,pass=0,land=0;
    vector<Record> high;
    void run(Start s,int d,int split,int e){
        ++tried;
        Air a{s.m};a.vy=s.vy;a.t=a.bounce=s.t;
        for(int i=a.t+1;i<=60;i++){
            int u=a.test(i<=split?d:e);
            if(i==31&&u!=3&&u!=-1)++pass;
            if(u==1)continue;
            if(i<=30||u!=-3||!live(a.m.f))return;
            ++land;
            if(a.m.s<288.390625f)return;
            high.push_back({d,split,e,a});
            auto &q=high.back();
            auto [x,y,z,v,b,f]=a.m;
            Entry ent;
            if(!startPoint(f,x,z,ent))return;
            ent.input.s=v;ent.input.a=b;
            Contacts c;
            for(int t:{0,8192,-8192,16384,-16384}){
                Exit r;
                if(!roll(ent,slide303(ent.input,t,1),c,r)||r.end.s<288.390625f)continue;
                q.rel=r;q.stick=t;break;
            }
            return;
        }
    }
};
void scan(vector<Start> starts,bool old){
    vector<Count> rows(starts.size());
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(int i=0;i<int(starts.size());i++){
        for(int d=old?-8192:-16384;d<32768;d+=2048)
         for(int split=old?3:10;split<=(old?30:28);split+=old?3:6)
          for(int e=-16384;e<=(old?30720:16384);e+=2048)rows[i].run(starts[i],d,split,e);
    }
    int n=0,pass=0,land=0,high=0,rel=0,near=0;
    for(size_t i=0;i<rows.size();i++){
        const auto &s=starts[i];const auto &r=rows[i];
        n+=r.tried;pass+=r.pass;land+=r.land;
        for(auto &a:r.high){
            high++; near+=a.land.m.a>=-23632 && a.land.m.a<=-23201;
            printf("%zu,",i);
            auto put=[](M m){printf("%.9g,%.9g,%.9g,%.9g,%d,%d,",m.x,m.y,m.z,m.s,m.a,m.f);};
            put(s.start);printf("%d,%d,",s.air,s.t);put(s.m);
            printf("%d,%d,%d,%d,",a.d,a.split,a.e,a.land.t);put(a.land.m);
            if(a.rel.q){
                ++rel;
                printf("%d,%d,",a.stick,a.rel.q);
                put(a.rel.end);
                printf("%d\n",int(s16(a.rel.end.a+14216)));
            }else puts(",,,,,,,,");
        }
    }
    fprintf(stderr,"%s starts %zu schedules %d pass31 %d landed %d high %d aimedYaw %d relaunch %d\n",
        old?"delayed":"ground",starts.size(),n,pass,land,high,near,rel);
}
}
int main(int argc,char**argv){
    assert(argc==3);
    setup();indexCeilings();
    puts("index,start_x,start_y,start_z,start_speed,start_yaw,start_floor,first_dir,bounce_t,bounce_x,bounce_y,bounce_z,bounce_speed,bounce_yaw,bounce_floor,dir,split,end_dir,land_t,x,y,z,speed,yaw,floor,slide_dir,quarter,rel_x,rel_y,rel_z,rel_speed,rel_yaw,rel_floor,rel_yaw_minus_t11");
    early::scan(early::delayed(argv[1],argv[2]),true);
    early::scan(early::grounded(),false);
}
