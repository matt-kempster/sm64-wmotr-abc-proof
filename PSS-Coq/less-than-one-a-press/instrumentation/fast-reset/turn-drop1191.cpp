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

// The last two ground turns and the final quarter identify each approach.
// Use the complete X,Z,Y after the drop. The stored floor is the new one.
struct Drop {
    int previous=0, quarter=0;
    bool w1191=false, w1190=false;
    void step(int q,float,float,float,int f,float,float){
        previous=f; quarter=q;
    }
    void touch(int q,float r,int id,float,float,float){
        if (q && r==50) {
            w1191 |= id==1191;
            w1190 |= id==1190;
        }
    }
};
// Optional level-wide drop inventory for the airborne slide search.
bool highLip=false;
void survey(int bank,const vector<Seed>& rows,int expected){
    assert(int(rows.size())==expected);
    int saved=0, air=0, blocked=0;
    #pragma omp parallel reduction(+:saved,air,blocked)
    {
        ostringstream out; out<<setprecision(11);
        #pragma omp for schedule(dynamic,64)
        for(int i=0;i<int(rows.size());++i){
            auto b=rows[i];M m=b.m;int last=0,previous=0;
            for(int t=b.t+1;t<=3750 && fabsf(m.s)>=255;t++){
                Drop obs;
                int hit=frame(m,obs);
                if(hit>0){previous=last;last=hit;}
                if(hit<-1){++blocked;break;}
                if(hit!=-1)continue;
                ++air;
                if(highLip ? (m.y>=-3400 && fabsf(m.s)>=270) :
                    (0<=m.x && m.x<=3000 && -7200<=m.z && m.z<=-4000)){
                    ++saved;
                    out<<bank<<" "<<b.batch<<" "<<b.id<<" "<<t<<" "
                       <<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<" "
                       <<obs.previous<<" "<<last<<" "<<previous<<" "<<obs.quarter<<" "
                       <<obs.w1191<<" "<<obs.w1190<<"\n";
                }
                break;
            }
            if(out.tellp()>250000){
                #pragma omp critical
                cout<<out.str();
                out.str("");out.clear();
            }
        }
        #pragma omp critical
        cout<<out.str();
    }
    cout.flush();
    cerr<<"bank "<<bank<<" rows "<<rows.size()<<" blocked "<<blocked
        <<" air "<<air<<" retained "<<saved<<endl;
}
// Reconstruct just the last update from the two "before" rows of the
// controller replay. The Rocq branch begins at the final radius-50 query.
void quarters(M m,float x,float z){
    Verbose trace;
    int hit=frame(m,trace);
    assert(hit==-1 && m.x==x && m.z==z);
    printf("drop");m.print();puts("");
}
#ifndef PSS_PIN_RETURN
int main(int argc,char** argv){
    init();
    highLip = argc==2 && string(argv[1])=="--high-lip";
    if(argc==2 && string(argv[1])=="--trace"){
        quarters({1471.51806640625f,-2300.58251953125f,-6296.64208984375f,
                  293.08380126953125f,18918,1501},1685.6417236328125f,-6269.22119140625f);
        quarters({1575.1424560546875f,-2287.62353515625f,-6266.39892578125f,
                  289.17120361328125f,19402,1502},1687.125f,-6269.9658203125f);
        return 0;
    }
    survey(0,inputs(),1381711);
    survey(1,walks("../west1509/bends",100000),1477490);
    survey(2,walks("../west1509/seeds",10000),5092515);
    survey(3,walks("../sweep1184/seeds",0),4679593);
    survey(4,walks("../sweep1184/east-seeds",0),1668200);
    survey(5,walks("../sweep1184/tune-seeds",0),955324);
}
#endif
