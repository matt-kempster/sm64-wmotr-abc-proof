// Ground-only survey of the rear-wall reset. Verify individual inputs in JP.
#include "pair1198.h"
struct Best {
    size_t n=0;
    double score=1e20;
    string data;
    void keep(double d, int row, const M& root, int k, const M& m, const vector<int>& seq) {
        n++;
        if(d>=score)return;
        score=d;
        ostringstream out;
        out<<setprecision(10)<<row<<" from "<<root.x<<" "<<root.s<<" at "<<k<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" via";
        for(int w:seq) out<<" "<<w;
        data=out.str();
    }
};
map<string,Best> best;
constexpr float speed=315.6427001953125f;
long long steps=0;

void test(int row,M root){
    auto m=root;
    vector<int> seq;
    int prev=0;
    for(int k=1;k<=110&&fabs(m.s)>=275;++k){
        Pair o;
        int w=frame(m,o);
        steps++;
        auto add=[&](const char* key,double cost){ best[key].keep(cost,row,root,k,m,seq);};
        if(o.pair) add("pair",-abs(m.s));
        if(w<0)break;
        if(w)seq.push_back(w);
        if(w==1041 && m.s<0) {
            add("1041speed",m.s);
            add("1041yaw",abs(int(s16(m.a+7328))));
            add("1041xz",hypot(m.x-1366.56,m.z+5119.65));
        }
        if(w==1189 && m.s>0) {
            add("1189speed",-m.s);
            add("1189yaw",abs(int(s16(m.a+14322))));
            if(prev==1041 || prev==1045) add("via1041",-m.s);
        }
        if(w)prev=w;
        if(m.x<1000 || m.x>2450 || m.z< -5600 || m.z> -3700 || m.y< -3000 || m.y> -1750)continue;
        double dist=hypot(m.x-1828.857178,m.z+4838.272461);
        if(m.s>0){
            add("regionSpeed",-m.s);
            add("regionYaw",abs(int(s16(m.a+20696))));
            if(dist<20)add("near1512",-m.s);
            if(m.s>=speed+5)add("fast1512",dist);
            if(m.s>=310)add("310yaw",abs(int(s16(m.a+20696))));
        }
        // Diagnostic only. Keep XYZ and compare with the known prepared tail.
        if(m.s<308)continue;
        for(int j=1;j<=5;j++){
            M p=m; p.s=speed+3+j; p.a=-20696;
            bool good=true;
            for(int i=1;i<=j;i++)if(frame(p)!=(i==j?1041:0)){good=false;break;}
            if(!good||frame(p)||frame(p)||frame(p)!=1189||hypot(p.x-1903.3,p.z+5795.4)>.5)continue;
            for(int i=1;i<=4;i++){
                Pair obs;
                int t=frame(p,obs);
                if(i<4?t!=0:t!=-1||!obs.pair||p.x<919){good=false;break;}
            }
            if(good) {
                add("transfer",speed+3+j-m.s);
                add("transferYaw",abs(int(s16(m.a+20696))));
                add(("in"+to_string(j)).c_str(),speed+3+j-m.s);
            }
        }
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    init();
    ifstream in(argv[1]);
    if(!in)return 1;
    int row,n=0;
    M root;
    while(in>>row>>root.x>>root.y>>root.z>>root.s>>root.a>>root.f){
        test(row,root);
        if(row!=++n)return 1;
    }
    if(!n||!in.eof())return 1;
    cout<<"rows "<<n<<" steps "<<steps<<"\n";
    for(const auto &[k,b]:best)cout<<k<<" "<<b.n<<" "<<b.score<<" "<<b.data<<"\n";
}
