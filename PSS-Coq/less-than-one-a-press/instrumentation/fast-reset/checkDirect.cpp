// Replay a complete JP direct_jp.py trace from the supplied ground
// position. The measured directions and requested table bins drive
// independent calculator paths. Neither path is reset to later JP poses.
#ifdef NDEBUG
#error "This trace checker requires assertions."
#endif
#define PSS_EARLY_DIRECT_LIBRARY
#include "earlyDirect.cpp"
#include "first_slide.h"

constexpr int airSlide=0x0300088e,freeFall=0x0100088c;
struct Frame{
    M m;
    float vy;
    int act,timer,state;
};
int diff(const Frame &a,const Frame &b){
    auto same=[](float x,float y){return memcmp(&x,&y,sizeof x)==0;};
    return (!same(a.m.x,b.m.x)<<0)|(!same(a.m.y,b.m.y)<<1)|(!same(a.m.z,b.m.z)<<2)
          |(!same(a.m.s,b.m.s)<<3)|((a.m.a!=b.m.a)<<4)|((a.m.f!=b.m.f)<<5)
          |(!same(a.vy,b.vy)<<6)|((a.act!=b.act)<<7)|((a.timer!=b.timer)<<8)
          |((a.state!=b.state)<<9);
}
Frame update(Trial &path,const Start &row,int t,int d,float magnitude) {
    // advance models full stick only. Reject trace data outside its scope.
    assert(magnitude==32.f);
    if(!t){
        Entry p{};Contacts c{};Exit e{};
        float x=row.speed==330?5245.66846f:5299.62354f;
        float z=row.speed==330?5238.47168f:5259.45947f;
        assert(startPoint(1597,x,z,p));
        assert(p.input.y==(row.speed==330?-242.481827f:-239.706772f));
        p.input.a=row.yaw;p.input.s=row.speed;
        Motion m=slide303(p.input,d,magnitude/32.f);
        assert(roll(p,m,c,e));
        path.a.m=e.end;
    }else{
        int q=0;
        assert(advance(path,d,q)==1&&q==4);
    }
    assert(path.a.t==t);
    return {path.a.m,path.a.vy,path.transfer?freeFall:airSlide,path.transfer?0:t,0};
}
// Print a full set of signed differences as JP minus calculator.
void detail(const char *label,int t,const Frame &jp,const Frame &calc){
    printf("%s %d %d %.17g %.17g %.17g %.17g %d %d %.17g %d %d %d\n",label,t,diff(jp,calc),
           double(jp.m.x)-calc.m.x,double(jp.m.y)-calc.m.y,double(jp.m.z)-calc.m.z,double(jp.m.s)-calc.m.s,
           int(s16(jp.m.a-calc.m.a)),jp.m.f-calc.m.f,double(jp.vy)-calc.vy,
           jp.act-calc.act,jp.timer-calc.timer,jp.state-calc.state);
}
int main(int argc,char **argv){
    assert(argc==2||argc==3);
    bool verbose=argc==3&&string(argv[2])=="all";
    init();indexCeilings();
    ifstream in(argv[1]);assert(in);
    int total=0,bad=0,bins=0,different=0;
    double maxGap=0,maxSpeed=0;
    int maxYaw=0;
    set<tuple<int,int,string>> seen;
    string line;
    while(getline(in,line)){
        if(line.find_first_not_of(" \t\r")==string::npos)continue;
        istringstream header(line);
        string tag,kind;int speed,yaw;
        assert(header>>tag>>speed>>yaw>>kind);
        assert(tag=="start"&&(kind=="fall"||kind=="slide")&&seen.emplace(speed,yaw,kind).second);
        auto it=find_if(begin(rows),end(rows),[&](Start e){return e.speed==speed&&e.yaw==yaw;});
        assert(it!=end(rows));
        Trial measured{},ideal{};
        int unequal=0,wrong=0,first=-1;
        string crossed;
        cout<<"start "<<speed<<" "<<yaw<<" "<<kind<<"\n";
        for(int t=0;t<=33;++t){
            assert(getline(in,line));
            istringstream row(line);
            int i,x,y,d,actual;float mag;
            Frame jp{};
            assert(row>>tag>>i>>x>>y>>d>>actual>>mag>>jp.act>>jp.m.x>>jp.m.y>>jp.m.z
                   >>jp.m.s>>jp.m.a>>jp.m.f>>jp.vy>>jp.timer>>jp.state);
            assert(tag=="state"&&t==i&&-128<=x&&x<128&&-128<=y&&y<128);
            if((uint16_t(d)>>4)!=(uint16_t(actual)>>4)){
                crossed+=(crossed.empty()?"":",")+to_string(t);bins++;
            }
            auto observed=update(measured,*it,t,actual,mag);
            auto planned=update(ideal,*it,t,d,32.f);
            if(!t)assert(!diff(planned,Frame{it->state,0,airSlide,0,0}));
            if(diff(jp,observed)){bad++;wrong++;}
            if(diff(jp,planned)){different++;unequal++;if(first<0)first=t;}
            maxGap=max(maxGap,hypot(double(jp.m.x)-planned.m.x,double(jp.m.z)-planned.m.z));
            maxSpeed=max(maxSpeed,abs(double(jp.m.s)-planned.m.s));
            maxYaw=max(maxYaw,abs(int(s16(jp.m.a-planned.m.a))));
            if(jp.m.f==1541){
                float h;
                assert(floorAt(jp.m.x,jp.m.y,jp.m.z,h)==1541);
                printf("over1541 t%d gap%.6f\n",t,jp.m.y-h);
            }
            if(verbose||diff(jp,observed))detail("measured",t,jp,observed);
            if(verbose)detail("ideal",t,jp,planned);
            if(t==33){
                assert(jp.act==(kind=="fall"?freeFall:airSlide));
                printf("end measuredDiff%d idealDiff%d first%d bins[%s] switch%d",wrong,unequal,first,crossed.c_str(),measured.transfer);
                jp.m.print();
                printf(" gap%.6f\n",hypot(double(jp.m.x)-1500,double(jp.m.z)+2776));
                detail("finalIdeal",t,jp,planned);
            }
            total++;
        }
        assert(getline(in,line)&&line.rfind("end 33 ",0)==0);
    }
    assert(seen.size()==12&&total==408);
    printf("frames %d measuredDiff %d idealDiff %d changedBins %d\n",total,bad,different,bins);
    printf("maxIdeal horizontal%.9f speed%.12f yaw%d\n",maxGap,maxSpeed,maxYaw);
    return bad!=0;
}
