// Compare terminal envelopes on exactly the same 1585 mesh, timer gate,
// turning allowance and static wall bounds as back1585.cpp.
// These are necessary tests only. Ignore X at the box, allow Z=5653.
#define PSS_BACK1585_LIBRARY
#include "back1585.cpp"

namespace alternatives {
enum Goal { low, allZ, waiting, directZ, directSlide, countGoals };
const char *goal[]={"low","intact_or_higher","opened_Z","opened_freefall","opened_slide"};
struct Row {
    Row1585 r;
    unsigned masks[countGoals]={};
    explicit Row(Row1585 p): r(p) {
        float h=r.y,v=37.5f;
        for(int n=1;n<=29;n++){
            for(int q=0;q<4;q++)h+=v*.25f;
            v=max(-75.f,v-4.f);
            unsigned bit=1u<<n;
            if(h>=-4424&&h< -4370)masks[low]|=bit;
            // Grant every higher press even if the box has a ceiling.
            if(h>=-4424)masks[allZ]|=bit;
            if(h>=-4435)masks[waiting]|=bit;
            if(h>=-4325&&h<=-4115)masks[directZ]|=bit,masks[directSlide]|=bit;
        }
        assert(h< -4435 && v<0 && masks[low]==p.mask);
    }
    bool passes(const Bounds1585 &b,int g,int k,int n,bool walls) const {
        if(!(masks[g]&(1u<<n)))return false;
        if(g==directSlide) {
            // No need for Z or a freefall switch at a live star.
            if(k!=n)return false;
            return max(double(r.z+(r.z>=0)),walls?-1689.:-8192.)+
                b.before[n]+(walls?356:0)>=5653.;
        }
        Row1585 row=r;row.mask=masks[g];
        return b.keep(row,k,n,walls,5653.);
    }
    bool possible(const Bounds1585 &b,int g,bool walls) const {
        for(unsigned mask=masks[g];mask;mask&=mask-1){
            int n=__builtin_ctz(mask);
            for(int k=(g==directSlide?n:0);k<=(g==directSlide?n:n-1);k++)
                if(passes(b,g,k,n,walls))return true;
        }
        return false;
    }
};
vector<Row> rows;
// First passing speed on a 0.001 grid. Not a minimum playable speed.
int first(int g,int yaw,bool walls){
    auto any=[&](int s){
        Bounds1585 b(s/1000.,yaw);
        for(auto &r: rows)if(r.possible(b,g,walls))return true;
        return false;
    };
    int lo=135000,hi=400000;
    assert(!any(lo)&&any(hi));
    while(hi-lo>1){
        int m=(lo+hi)/2;
        if(any(m))hi=m;else lo=m;
    }
    assert(!any(hi-1)&&any(hi));
    return hi;
}
// Save separate contiguous Z runs for every timing, not just the row
// with the smallest threshold. A row represents the whole triangle slice.
void boxes(ofstream &o,int s,int yaw,bool walls,int g){
    Bounds1585 b(s/1000.,yaw);
    for(int n=1;n<=29;n++)for(int k=(g==directSlide?n:0);k<=(g==directSlide?n:n-1);k++){
        int start=-1,xhigh=-8192;
        for(int i=0;i<=int(rows.size());i++){
            if(i<int(rows.size()) && rows[i].passes(b,g,k,n,walls)){
                if(start<0)start=i;
                xhigh=max(xhigh,rows[i].r.xhi);
            }else if(start>=0){
                const auto &a=rows[start].r,&e=rows[i-1].r;
                o<<goal[g]<<','<<s<<','<<yaw<<','<<walls<<','<<k<<','<<n
                  <<",-6870,"<<xhigh<<','<<e.y<<','<<a.y<<','<<a.z-(a.z<=0)
                  <<','<<e.z+(e.z>=0)<<','<<(i-start)<<'\n';
                start=-1;xhigh=-8192;
            }
        }
    }
}
// Enclose BOTH archived via1220 surveys, including positions and
// speeds between the observed rows. Physical access is not assumed.
void cover(int zlo,int zhi,double speed,int yaw){
    Bounds1585 b(speed,yaw);
    cout<<"enclosure "<<zlo<<".."<<zhi<<" "<<speed<<" "<<yaw;
    for(int g=0;g<countGoals;g++){
        int survivors=0;double closest=-1e6;
        for(int z=zlo;z<=zhi;z++){
            auto &r=rows.at(z+1778);
            survivors+=r.possible(b,g,true);
            for(unsigned mask=r.masks[g];mask;mask&=mask-1){
                int n=__builtin_ctz(mask);
                if(g==directSlide)closest=max(closest,z+356+b.before[n]);
                else for(int k=0;k<n;k++){
                    Row1585 f=r.r;f.mask=mask;
                    if(b.keep(f,k,n,true,-1e6))closest=max(closest,z+356+b.after[k][n]);
                }
            }
        }
        assert(survivors==0);
        cout<<' '<<survivors<<'@';
        if(closest==-1e6)cout<<"no_switch";
        else cout<<fixed<<setprecision(3)<<ceil(closest*1000)/1000;
    }
    cout<<'\n';
}
void cohort(const string &name){
    ifstream in(name);string line;assert(getline(in,line));
    int total=0,hit[countGoals]={};
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');istringstream ss(line);
        float discard;for(int i=0;i<14;i++)assert(ss>>discard);
        float h,z,v;int yaw,n;assert(ss>>h>>z>>v>>yaw>>n);
        auto &r=rows.at(int(z)+1778);
        assert(r.r.y==h&&r.r.last==n);
        Bounds1585 b(v,abs(yaw));total++;
        for(int g=0;g<countGoals;g++)hit[g]+=r.possible(b,g,true);
    }
    assert(total>0&&hit[low]==0);
    cout<<"recorded "<<total;for(int h:hit)cout<<' '<<h;cout<<'\n';
}
}
int main(int argc,char**argv){
    using namespace alternatives;
    assert(argc>=3);init();directions();bands();mesh();
    for(auto &r:floorRows)rows.emplace_back(r);
    assert(rows.size()==4826);
    // Working reference from a supplied 1601 rebound.
    for(int g:{low,allZ,waiting})assert(rows.at(-497+1778).passes(
        Bounds1585(259.4929504394531,4384),g,16,25,false));
    ofstream o(argv[1]);assert(o);o<<fixed<<setprecision(12);
    o<<"goal,speed_thousandths,abs_yaw_min,walls,slide_moves,total_moves,x_lo,x_hi,y_lo,y_hi,z_lo,z_hi,queries\n";
    cout<<"yaw walls";for(auto g:goal)cout<<' '<<g;cout<<'\n';
    for(int a:{0,4000,4384,6800})for(bool w:{false,true}){
        cout<<a<<' '<<w;
        for(int g=0;g<countGoals;g++){
            int v=first(g,a,w);cout<<' '<<v;
            boxes(o,v,a,w,g);
            if(w && a==4384)boxes(o,259493,a,w,g);
        }
        cout<<'\n';
    }
    o.close();assert(o);
    cover(-1543,-833,250.125,4621);
    cover(-1543,-833,250.125,4150);
    for(int i=2;i<argc;i++)cohort(argv[i]);
}
