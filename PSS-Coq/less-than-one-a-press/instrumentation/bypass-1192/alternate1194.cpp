// Alternative approaches near 1194, 1038 and 1189.
#include "../late-1042/search/motion.h"
struct Events {
   bool outer=false;
   int pair=0;
   void step(int,float,float,float,int,float,float){outer=false;}
   void touch(int q,float r,int w,float,float,float){
      if(q&&r==50&&outer&&(w==1034||w==1038))pair=w;
      outer=q&&r==50&&w==903;
   }
};

constexpr float X=1889.306640625f, Z=-5819.15185546875f, S=312.692230224609375f;
constexpr int A=-14033;
double d(M a){return hypot(a.x-X,a.z-Z);}
int da(M a){return abs(int(s16(a.a-A-(a.s<0?32768:0))));}
struct Entry {long count=0; double gap=1e10;string row;};
struct Start {string path;int id,k;M m;string seq;};
map<string,Entry> stats;


void test(string key,double val,const Start &p,M m,int a,int k,string seq){
    auto &s=stats[key];
    s.count++;
    if(val<s.gap){
        s.gap=val;
        ostringstream o;
        o<<setprecision(10)<<p.path<<" "<<p.id<<" "<<p.k<<" "<<p.m.x<<" "<<p.m.y<<" "<<p.m.z<<" "<<p.m.s<<" "<<p.m.a<<" "<<a<<" "<<k<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<seq;
        s.row=o.str();
    }
}
vector<Start> cuts;
void run(string path,int id,M m,int start){
    assert(id==6249);
    for(int k=start+1;k<=3654;k++){
        int w=frame(m);
        assert(w>=0);
        if(k>=3649)cuts.push_back({path,id,k,m,""});
    }
}

void scan(){
    long trials=0;
    #pragma omp parallel for reduction(+:trials) schedule(dynamic)
    for(size_t i=0;i<cuts.size();i++){
        auto &p=cuts[i];
        for(int a=-32768;a<=32767;a++){
            M m=p.m;m.a=a;
            string seq;
            int last=0;
            trials++;
            for(int k=p.k+1;fabs(m.s)>=301;k++){
                Events e;
                int w=frame(m,e);
                if(e.pair){
                    #pragma omp critical
                    test("preparedPair",0,p,m,a,k,seq);
                }
                if(w<0)break;
                if(!w)continue;
                seq+="-"+to_string(w);
                if((w==1189||w==1190)&&m.s>0&&sn(m.a)<0&&cs(m.a)>0){
                    #pragma omp critical
                    {
                        int err=da(m);
                        double miss=d(m);
                        string cls=last==1034||last==1038?"1038":last==1037||last==1042?"1042":last==1041||last==1045?"1041":"other";
                        test(cls+"-all",err,p,m,a,k,seq);
                        if(m.s>=S) {
                            test(cls+"-angle",err,p,m,a,k,seq);
                            if(miss<100)test(cls+"-near",err,p,m,a,k,seq);
                            if(err<1024)test("fast-angle",miss,p,m,a,k,seq);
                        }
                        if(err<1024)test("aim",-m.s,p,m,a,k,seq);
                        if(!err)test("exact",-m.s,p,m,a,k,seq);
                        if(miss<100&&err<1024)test("joint",-m.s,p,m,a,k,seq);

                    }
                }
                last=w;
            }
        }
    }
    cout<<"trials "<<trials<<endl;
}

M departure(int wall,float z,float s,int a){
    const auto &t=ts[wall];
    float x=(50.f-t.o-z*t.z)/t.x,y=0;
    int f=floorAt(x,-1500,z,y);
    return {x,y,z,s,a,f};
}

void arc(int wall,float speed,int yaw,int first,int last,int scale,int updates,float tx,float tz){
    int count=0,near=0,good=0;
    double closest=1e9;
    M best{},out{};
    for(int i=first*scale;i<=last*scale;++i){
        M p{};
        if(wall==0){
            float z=i/float(scale),y=0;
            int f=floorAt(1700,-1500,z,y);
            p={1700,y,z,speed,yaw,f};
        }else p=departure(wall,i/float(scale),speed,yaw);
        if(!p.f)continue;
        M m=p;
        int w=0,k=1;
        for(;k<=updates;++k){
            w=frame(m);
            if(k==updates)break;
            if(wall==0&&k==1){if(w!=1044&&w!=1049)break;}
            else if(updates>=9&&k==updates-6){if(w!=1186)break;}
            else if(updates>=9&&k==updates-3){if(w!=1041&&w!=1045)break;}
            else if(w)break;
        }
        if(k!=updates||(w!=1189&&w!=1190))continue;
        count++;
        double miss=hypot(m.x-tx,m.z-tz);
        if(miss<closest){closest=miss;best=p;out=m;}
        if(miss>2.2)continue;
        near++;
        for(int j=1;j<=4;j++){
            Events e;
            int u=frame(m,e);
            if(u==-1&&j==4&&e.pair&&m.x>=919){
                // Enclosing interval checked in alternate1194-prior.py.
                if(wall==0)assert(p.z>=-4295.25f&&p.z<=-4286.25f);
                good++;
                if(miss<.001){cout<<"launch "<<wall;p.print();m.print();cout<<endl;}
            }
            if(u<0)break;
        }
    }
    cout<<"arc "<<wall<<" "<<(last-first)*scale+1<<" "<<count<<" "<<near<<" "<<good<<" "<<closest;
    best.print();out.print();cout<<endl;
}

int main(){
    init();
    // Row 6249 of air1044/starts, JP sample 3608. See alternate1194.py.
    run("via1135",6249,{-5816.02685546875f,-4587.f,6095.443359375f,-379.55712890625f,0,1794},3608);
    assert(cuts.size()==6);
    scan();
    for(auto &[name,s]:stats)cout<<name<<" "<<s.count<<" "<<setprecision(10)<<s.gap<<" "<<s.row<<endl;
    arc(1042,-S-3,-7617,-5678,-5272,128,3,X,Z);
    arc(1041,-S-3,-7617,-5196,-5156,2048,3,X,Z);
    arc(1044,-321.89599609375f,-11678,-4450,-4350,2048,9,1890.23193359375f,-5817.5849609375f);
    arc(0,322.89599609375f,-19890,-4330,-4250,2048,10,1890.23193359375f,-5817.5849609375f);
}
