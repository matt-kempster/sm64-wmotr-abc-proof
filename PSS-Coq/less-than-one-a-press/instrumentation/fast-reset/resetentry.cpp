// Pull the widened final-flight rows back to their ordinary departure.
// A nonempty result is a necessary-condition hull only. No join between
// independent controller histories, and no reset after this departure.
#define PSS_LEAD19_LIBRARY
#include "lead19.cpp"
#include <sstream>
#include <iomanip>
namespace join {
using namespace cover;
struct Row{
    int phase,j,n,f,x,X,z,Z;
    float y,Y;
    vector<pair<int,int>> bins;
    vector<Step> pieces;
    void tile(int size){
        auto &t=ts[f];
        for(int a=x;a<X;a+=size)for(int b=z;b<Z;b+=size){
            Step p=none;
            for(int i=a;i<min(X,a+size);i++)for(int k=b;k<min(Z,b+size);k++){
                if(!t.contains(i,k))continue;
                float h=t.floor(i,k);
                if(h<y-.002f||h>Y+.002f)continue;
                add(p,{{float(i),float(i+1)},h,{float(k),float(k+1)}});
            }
            if(p.y.l<=p.y.h)pieces.push_back(p);
        }
        assert(!pieces.empty());
    }
};
struct AirBounds{
    vector<I> xs,zs;
    AirBounds(int lo,int hi,int j,int n){
        for(int i=0;i<j;i++){
            int m=n+1+i;
            I x=nil,z=nil;
            for(int t=(lo-i*513)&~15;t<=hi+i*513;t+=16){
                int delta=max({0,t+22689,-23728-t-15});
                double low=max(-.16*m,-1.16*m+delta/256.);
                double high=min(2.86*m,3.092*m-7.*delta/4096);
                if(290.+low>293.+high+.01)continue;
                I v(float(289.99+low),float(293.01+high));
                x=hull(x,v*sn(t));z=hull(z,v*cs(t));
            }
            assert(x.l<=x.h&&z.l<=z.h);
            xs.push_back(x*.25f+pad);zs.push_back(z*.25f+pad);
        }
    }
};
// Uncached coordinates never yield an exclusion.
bool outside(Step p){
    return p.x.l<=0||p.z.l<=0||p.x.h>8191||p.z.h>8191;
}
int test(Step& p,const Row& r,const AirBounds& v,int q){
    p.y=p.y+I(-80,.002f);
    for(int i=0;i<r.j;i++){
        for(int u=0;u<(i?4:q);u++){
            if(i||u){
                if(outside(p))return 3;
                if(!clear(p,0))return 0;
            }
            pre(p,30,50);pre(p,150,50);
            p.x=p.x-v.xs[i];p.z=p.z-v.zs[i];
            p.y=p.y+float(r.j-i-1)+pad;
        }
        pre(p,30,24);pre(p,60,50);
    }
    if(outside(p))return 3;
    if(!clear(p,100,false))return 1;
    if(!clear(p,100,true))return 2;
    return 4;
}
string solve(Row& r,int size,int span){
    r.tile(size);
    Step from=none;
    int mask=0,uncertain=0,stat[5]={};I yaw=nil;
    for(auto [a,b]:r.bins)for(int l=a;l<=b;l+=span){
        int h=min(l+span-1,b);
        AirBounds v(l,h,r.j,r.n);
        for(auto p:r.pieces)for(int q=1;q<=4;q++){
            auto w=p;int k=test(w,r,v,q);stat[k]++;
            if(k==3)uncertain|=1<<(q-1);
            if(k==4){
                mask|=1<<(q-1);add(from,w);yaw=hull(yaw,{float(l-r.j*513),float(h+r.j*513)});
            }
        }
    }
    ostringstream out;
    out<<r.phase<<','<<r.j<<','<<r.n<<','<<r.f;
    for(int c:stat)out<<','<<c;
    out<<','<<mask<<','<<uncertain;
    if(mask)out<<setprecision(16)<<','<<from.x.l<<','<<from.x.h<<','<<from.y.l<<','<<from.y.h
               <<','<<from.z.l<<','<<from.z.h<<','<<yaw.l<<','<<yaw.h;
    else out<<",,,,,,,,";
    return out.str();
}
}
int main(int argc,char**argv){
    assert(argc==4||argc==5);
    if(argc==5)cover::supportStride=atoi(argv[4]);
    int stride=cover::supportStride;
    assert(stride>=1&&stride<=1024&&(stride&(stride-1))==0);
    setup();cover::supportY=I(-1500,-140);cover::prepare();
    ifstream in(argv[1]);string line;assert(in&&getline(in,line));
    int size=atoi(argv[2]),span=atoi(argv[3]);assert(size>0&&span>0);
    vector<join::Row> rows;
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream is(line);join::Row r;int count;float lo,hi;
        assert(is>>r.phase>>r.j>>r.n>>r.f>>count>>r.x>>r.X>>r.y>>r.Y>>r.z>>r.Z>>lo>>hi);
        assert(r.x>0&&r.z>0);
        int a,b;char i,k;
        while(is>>a){
            assert(is>>i>>k>>b);assert(i=='.'&&k=='.'&&a<=b);r.bins.emplace_back(a,b);
        }
        if(!r.bins.empty())rows.push_back(r);
    }
    assert(!rows.empty());
    vector<string> result(rows.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(rows.size());i++){
        result[i]=join::solve(rows[i],size,span);
        if((i+1)%10==0)fprintf(stderr,"Processed row %d of %zu\n",i+1,rows.size());
    }
    cout<<"landing_q,bounce_update,subsequent_moves,floor,earlier_contact,no_drop,no_support,unresolved,retained_pieces,quarter_mask,uncached_mask,x_lo,x_hi,y_lo,y_hi,z_lo,z_hi,launch_yaw_lo,launch_yaw_hi\n";
    for(auto &s:result)cout<<s<<'\n';
}
