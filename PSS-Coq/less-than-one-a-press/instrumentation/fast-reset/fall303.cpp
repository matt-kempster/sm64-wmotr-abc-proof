// Follow first positive freefalls from the complete static controller bank.
// No height cutoff on the drop. Omit exits, upwarps, ledge and ceiling effects
// as in the original freefall calculator. Confirm shortlisted cases in JP.
#include "return_bank.h"
#define main prior_descent
#include "land-drop1191.cpp"
#undef main

int main(int argc,char **argv){
    init();
    int divisions=argc>1?stoi(argv[1]):8;
    assert(divisions>0 && 65536%divisions==0);
    vector<int> angles={-1};
    for(int i=0;i<divisions;i++)angles.push_back(i*65536/divisions);
    vector<Record> candidates;
    set<tuple<float,float,float,float,int,int>> seen;
    long rows=0,positive=0,negative=0,low=0,high=0;
    for(auto r:readStarts()){
        ++rows;
        for(int t=r.t+1;t<=3750&&abs(r.m.s)>=286;++t){
            int w=frame(r.m);
            if(w>0)r.w=w;
            if(w==-1){
                auto& m=r.m;
                if(m.s<0){++negative;break;}
                ++positive;
                if(seen.emplace(m.x,m.y,m.z,m.s,m.a,m.f).second){
                    r.t=t;
                    candidates.push_back(r);
                    if(m.y<-3300)++low;
                    if(m.s>303)++high;
                }
            }
            if(w<0)break;
        }
    }
    cout<<"raw "<<rows<<" negative "<<negative<<" positive "<<positive<<" unique-positive "<<candidates.size()<<" below3300 "<<low<<" over303 "<<high<<endl;
    // A necessary condition for a direct freefall landing near 1510.
    // Keep constant facing, positive speed at least 140, side term in
    // [-10,10]. If one component points out of the box for every stick,
    // a positive net inward correction is needed even before accounting
    // for the additional distance travelled away. No bound on wall pushes.
    for(int minSpeed:{284,303}){
        map<int,int> walls;
        array<int,5> counts{};
        double minGap=1e9,minRate=1e9;
        for(auto& row:candidates){
            auto& p=row.m;if(p.s<=minSpeed)continue;
            ++walls[row.w];
            double x=p.x-993.0001220703125,z=p.z+5614.00048828125;
            double a=sn(p.a),b=cs(p.a);
            double rx=(x>=0?1:-1)*140*a-10*abs(b);
            double rz=(z>=0?1:-1)*140*b-10*abs(a);
            int side=0;
            auto add=[&](int d,double gap,double rate){
                side=d;minGap=min(minGap,gap-300);minRate=min(minRate,rate);
            };
            if(abs(x)>300&&rx>0)add(x<0?1:2,abs(x),rx);
            else if(abs(z)>300&&rz>0)add(z<0?3:4,abs(z),rz);
            ++counts[side];
        }
        cout<<"over "<<minSpeed<<" unclassified "<<counts[0]<<" away -X +X -Z +Z "
            <<counts[1]<<" "<<counts[2]<<" "<<counts[3]<<" "<<counts[4]
            <<" min gap "<<setprecision(10)<<minGap<<" min outward "<<minRate<<endl;
        for(auto [w,k]:walls)cout<<"last "<<w<<" count "<<k<<"\n";
    }
    vector<map<int,tuple<float,int,int,int,int,M>>> by;
    long long trials=0,landed=0,fast=0,highway=0;
    #pragma omp parallel reduction(+:trials,landed,fast,highway)
    {
        map<int,tuple<float,int,int,int,int,M>> top;
        #pragma omp for schedule(dynamic,64)
        for(int i=0;i<int(candidates.size());++i){
            for(int a:angles)for(int b:angles){
                ++trials;
                M p=candidates[i].m;
                Descent fall;
                int f=fall.trace(p,a,b);
                if(f>0&&f!=1652&&f!=1653){
                    ++landed;
                    if(p.s>303)++fast;
                    if(p.y>=-2600)++highway;
                    if(!top.count(f)||p.s>get<0>(top[f])||(p.s==get<0>(top[f])&&i<get<1>(top[f])))
                       top[f]={p.s,i,a,b,fall.ticks,p};
                }
                if(fall.ticks<=3)break;
            }
        }
        #pragma omp critical
        by.push_back(top);
    }
    cout<<"flight trials "<<trials<<" live "<<landed<<" fast "<<fast<<" high "<<highway<<"\n";
    map<int,tuple<float,int,int,int,int,M>> tops;
    for(auto& table:by)for(auto& [f,r]:table)
        if(!tops.count(f)||get<0>(r)>get<0>(tops[f])||
           (get<0>(r)==get<0>(tops[f])&&get<1>(r)<get<1>(tops[f])))tops[f]=r;
    for(auto& [f,r]:tops){
        auto [v,i,a,b,age,p]=r;
        auto& q=candidates[i];
        cout<<"floor "<<f<<" prefix "<<q.src<<" line "<<q.id<<" turn "<<q.w<<" drop "<<q.t<<" ";
        q.m.print(); cout<<" air "<<a<<" "<<b<<" age "<<age<<" land ";p.print();cout<<"\n";
    }
}
