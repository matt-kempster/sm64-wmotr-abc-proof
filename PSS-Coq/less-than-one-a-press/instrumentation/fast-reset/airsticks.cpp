// Retain each of the three XZ / speed / heading targets. The preceding
// height may vary where the air step will still land on quarter two.
// This calculator proposes bounce states, then plays every move forward.
#define PSS_AIMCORRIDOR_LIBRARY
#include "aimcorridor.cpp"
namespace earlier {
struct Goal {float x,z;int yaw,f;};
const Goal targets[]={
    {1592.4071044921875f,-2694.60791015625f,-23728,1541},
    {1588.1951904296875f,-2694.32763671875f,-23727,1220},
    {1592.3231201171875f,-2695.185791015625f,-23721,1541}};
constexpr float speed=292.61474609375f;
struct Cell {int j,n,f,x1,x2,z1,z2;};
struct Counts {int tested=0,arrival=0,exact=0,launch=0;};
map<pair<int,int>,Counts> count;
void search(int index,const vector<Cell>& cells,int n,int stride){
    auto t=targets[index];
    int trials=0;
    for(int split=0;split<n;split++)
    for(int d=0;d<(split?65536:1);d+=stride)
    for(int e=0;e<65536;e+=stride){
        trials++;
        auto stick=[&](int i){return i<split?d:e;};
        float x=t.x,z=t.z,s=speed;
        int a=t.yaw;
        for(int i=n-1;i>=0;i--){
            int k=stick(i);
            float dx=.25f*(s*sn(a)),dz=.25f*(s*cs(a));
            for(int u=0;u<4;u++){x-=dx;z-=dz;}
            float da=512.f*sn(k);
            int y=s16(a-int(da));
            if(s16(int(y+da))!=a)y=s16(y-1);
            if(s16(int(y+da))!=a)y=s16(y+2);
            if(s16(int(y+da))!=a){x=-1e4f;break;}
            a=y;s=(s+1.f-1.5f*cs(k))+.35f;
        }
        for(auto &c:cells){
            if(int(x)<c.x1||int(x)>c.x2||int(z)<c.z1||int(z)>c.z2||!ts[c.f].contains(x,z))continue;
            float h=ts[c.f].floor(x,z),u;
            if(floorAt(x,h,z,u)!=c.f||u!=h)continue;
            float H=h;
            for(int i=0;i<n;i++)for(int q=0;q<4;q++)H+=max(-75.f,2.f*c.j-4*i)*.25f;
            if(H<(index==2?-1919.165771484375f:-1919.0660400390625f)||H> -1904.8060302734375f)continue;
            auto& r=count[{c.f,c.j}];r.tested++;
            M initial{x,h,z,s,a,c.f};
            Air m{initial,2.f*c.j,0,c.j,c.j};bool live=true;
            for(int i=0;i<n;i++)if(m.test(stick(i))!=1){live=false;break;}
            if(!live)continue;
            r.arrival++;
            if(m.m.x!=t.x||m.m.z!=t.z||m.m.s!=speed||m.m.a!=t.yaw||m.m.y!=H||m.vy!=-75)continue;
            r.exact++;
            if(m.test(16384)!=-3||m.m.f!=t.f||m.m.y!=-1942.3060302734375f||m.m.s!=before.s)continue;
            Entry p;Contacts hit;Exit leave;
            if(!startPoint(t.f,m.m.x,m.m.z,p)||!p.airClear||p.prior.size)continue;
            // d is relative to stored slide yaw. Actual input access depends on camera.
            auto mv=slide303(m.m,-3376,1.f);
            if(mv.s!=motion.s||mv.yaw!=motion.yaw||!roll(p,mv,hit,leave)||leave.q!=1||fly(leave.end)!=3)continue;
            r.launch++;
            printf("result %d %d %d %d %.9g %.9g %.9g %.9g %d %d %d %d %.9g\n",
                   index,c.j,n,c.f,x,h,z,s,a,split,d,e,H);
        }
    }
    printf("trials %d %d %d\n",index,n,trials);fflush(stdout);
}
}
int main(int argc,char**argv){
    assert(argc==4);
    setup();indexCeilings();load(argv[1]);reference();
    map<int,vector<earlier::Cell>> cells;
    ifstream file(argv[2]);string line;
    while(getline(file,line)){
        earlier::Cell c;
        if(sscanf(line.c_str(),"cell %d %d %d %d %d %d %d",&c.j,&c.n,&c.f,&c.x1,&c.x2,&c.z1,&c.z2)==7)
            cells[c.n].push_back(c);
    }
    assert(cells.size()==6);
    int stride=stoi(argv[3]);assert(stride>=16&&stride%16==0);
    for(auto& [n,v]:cells)for(int k=0;k<3;k++)earlier::search(k,v,n,stride);
    for(auto& [cell,r]:earlier::count)printf("total %d %d %d %d %d %d\n",cell.first,cell.second,r.tested,r.arrival,r.exact,r.launch);
}
