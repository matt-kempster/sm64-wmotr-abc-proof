// Compare the six archived input banks, including their projected final walks.
#define main old_rory_survey
#include "rory_approach.cpp"
#undef main

// Same flat-walk projection and per-prefix deduplication as west1509.cpp
// and sweep1184.cpp. Retain the IDs needed by their two replay scripts.
vector<Seed> walks(const string &path, int offset) {
    ifstream p(path), a("../joint3603/angles");
    vector<Stick> sticks;
    Stick u;
    while(a >> u.a >> u.x >> u.y) sticks.push_back(u);
    assert(sticks.size()==7784);
    vector<Seed> out;
    Prefix b;
    M &m=b.m;
    while(p >> b.i >> b.t >> m.x >> m.y >> m.z >> m.s >> m.a >> m.f >> b.cam){
        bool seen[4097]={};
        set<tuple<float,float,int,int>> poses;
        for(auto v:sticks){
            int k=clamp(int(s16(v.a+b.cam-m.a)),-2048,2048);
            if(seen[k+2048]) continue;
            seen[k+2048]=true;
            M q=m;
            q.a=s16(m.a+k);
            q.s=(m.s+1.1f)-1.f;
            Track z;
            int hit=frame(q,z);
            if((hit!=0 && hit!=-3) || ts[q.f].y<.9998477f) continue;
            if(hit==-3 && abs(int(s16(ts[z.last].ang-q.a)))<0x71c8)
                q.a=s16(ts[z.last].ang+32768);
            if(poses.emplace(q.x,q.z,q.a,q.f).second)
                out.push_back({offset+b.i,(v.x+128)*256+v.y+128,b.t+1,q});
        }
    }
    assert(p.eof() && !out.empty());
    return out;
}

void check(string name, const vector<Seed> &rows, int expected) {
    assert(int(rows.size())==expected);
    vector<string> hits;
    int drops=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:drops)
    for(int i=0;i<int(rows.size());++i){
        const auto &b=rows[i];
        M m=b.m;
        int last=0, prev=0, at=0, next=0, stop=b.t, w=0;
        float turnSpeed=0;
        for(int t=b.t+1;t<=3750 && fabsf(m.s)>=255;++t){
            bool incoming=m.a==19536 && m.s>0;
            stop=t;
            w=frame(m);
            if(!at && incoming && w==1015){
                at=t; prev=last; turnSpeed=m.s;
            }
            if(at && last==1015 && w==1201 && m.a==19402 && m.s>0 && !next)
                next=t;
            if(w>0) last=w;
            if(w<0) break;
        }
        if(!at) continue;
        bool drop=next && last==1201 && w==-1;
        drops+=drop;
        ostringstream line;
        line<<setprecision(10)<<at<<" "<<name<<" "<<b.batch<<" "<<b.id<<" "<<b.t
            <<" "<<prev<<" "<<turnSpeed<<" "<<next<<" "<<(drop?stop:0)<<" "<<m.s;
        #pragma omp critical
        hits.push_back(line.str());
    }
    sort(hits.begin(),hits.end());
    for(auto &s:hits) cout<<s<<"\n";
    cout<<"# "<<name<<" rows "<<rows.size()<<" turns "<<hits.size()<<" drops "<<drops<<endl;
}

int main(){
    init();
    cout<<"# 1015 bank prefix stick start previous speed1015 1201 drop endSpeed\n";
    check("archive",inputs(),1381711);
    check("bend",walks("../west1509/bends",100000),1477490);
    check("rear",walks("../west1509/seeds",10000),5092515);
    check("sweep",walks("../sweep1184/seeds",0),4679593);
    check("mirror",walks("../sweep1184/east-seeds",0),1668200);
    check("tune",walks("../sweep1184/tune-seeds",0),955324);
}
