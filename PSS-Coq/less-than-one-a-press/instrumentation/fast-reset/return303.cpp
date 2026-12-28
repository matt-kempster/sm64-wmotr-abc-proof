// Static early launch search. A pass requires the chosen input poll
// to permit a slide, which is a separate question for the JP replay.
#include "return_bank.h"
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"

struct Launch {
    int row, t, wall, relative;
    float mag;
    M before;
    Exit off;
    Follow next;
};
struct Count {
    long long visited=0,eligible=0,tests=0,drops=0,fast=0,low=0,liveFloor=0,west=0;
    void combine(const Count& r){
        visited+=r.visited;eligible+=r.eligible;tests+=r.tests;drops+=r.drops;
        fast+=r.fast;low+=r.low;liveFloor+=r.liveFloor;west+=r.west;
    }
};
struct Scan {
    Count n;
    map<tuple<int,int,bool>,Count> by;
    vector<Launch> found;
};
// Positive deceleration reconstructs the uncapped horizontal vector.
// Direction is relative to stored slide yaw and magnitude is normalized.
Motion slide303(const M& m,int d,float mag){
    float vx=m.s*sn(m.a),vz=m.s*cs(m.a),f=cs(d);
    float n=sqrtf(vx*vx+vz*vz);
    if(f<0)f*=.5f+.5f*m.s/100.f;
    float loss=(m.f>=1782?.96f:.98f)+mag*f*.02f;
    vx+=vz*mag*sn(d)*.05f;
    vz-=vx*mag*sn(d)*.05f;
    float b=sqrtf(vx*vx+vz*vz);
    const auto& t=ts[m.f];
    float a=(m.f>=1782?8.f:10.f)*sqrtf(t.x*t.x+t.z*t.z);
    vx=(vx*n/b+a*sn(t.ang))*loss;
    vz=(vz*n/b+a*cs(t.ang))*loss;
    int yaw=angle(vz,vx),diff=s16(yaw-m.a);
    assert(abs(diff)<16384);
    return {vx,vz,sqrtf(vx*vx+vz*vz),s16(m.a+clamp(diff,-512,512))};
}
void scan(Scan &out,int id,const Record& row,int count,int levels,int mode,int threshold){
    M m=row.m;
    int w=0;
    for(int t=row.t+1;t<3750&&abs(m.s)>=threshold-10;++t){
        int u=frame(m);
        if(u<0)break;
        if(u>0)w=u;
        if(m.s<threshold-11 || (mode==2 && m.y< -2400))continue;
        ++out.n.visited;
        Entry e{};
        e.input=m;
        auto& p=e.input;
        wall(p.x,p.y+60,p.z,50,0);
        wall(p.x,p.y+30,p.z,24,0);
        float h;
        p.f=floorAt(p.x,p.y,p.z,h);
        if(!live(p.f))continue;
        const auto& floor=ts[p.f];
        bool automatic=abs(int(s16(floor.ang-p.a)))<16384 && floor.y<.9998477f;
        if(!automatic&&mode==0)continue;
        ++out.n.eligible;
        e.x=p.x;e.z=p.z;
        for(int j=-1;j<count*levels;j++){
            int d=j<0?0:(j%count)*(65536/count);
            float mag=j<0?0.f:float(1+j/count)/levels;
            auto a=slide303(p,d,mag);
            ++out.n.tests;
            if(a.s<=threshold)continue;
            ++out.n.fast;
            Contacts c;
            Exit off;
            if(!roll(e,a,c,off))continue;
            ++out.n.drops;
            Follow next=follow(off.end);
            auto &k=out.by[{p.f,off.edge,automatic}];
            ++k.drops;
            if(off.end.y<-2400){++k.low;++out.n.low;}
            if(next.arrival){++k.liveFloor;++out.n.liveFloor;}
            if(sn(a.yaw)<0){++k.west;++out.n.west;}
            out.found.push_back({id,t,w,j<0?-1:d,mag,p,off,next});
        }
    }
}
int main(int argc,char**argv){
    if(argc!=5 && argc!=6)return 2;
    int threshold=argc==6?stoi(argv[5]):303;
    assert(threshold>=200);
    int count=stoi(argv[1]),levels=stoi(argv[2]);
    // 0 requires the automatic selector, 1 grants the action, 2 also
    // limits the initial support to the high part of the return.
    int mode=stoi(argv[3]); assert(0<=mode&&mode<=2);
    assert(count>0&&65536%count==0&&levels>0);
    init();indexCeilings();regression();
    auto rows=readStarts();
    vector<Scan> batches(omp_get_max_threads());
    #pragma omp parallel for schedule(static)
    for(int i=0;i<(int)rows.size();i++)
        scan(batches[omp_get_thread_num()],i,rows[i],count,levels,mode,threshold);
    ofstream stream(argv[4]);assert(stream);
    stream<<setprecision(10);
    Count sum;
    map<tuple<int,int,bool>,Count> groups;
    for(auto& b:batches){
        sum.combine(b.n);
        for(auto& [k,a]:b.by)groups[k].combine(a);
        for(auto& r:b.found){
            const auto& src=rows[r.row];auto& m=r.before;auto& p=r.off.end;
            stream<<src.src<<" "<<src.id<<" "<<r.t<<" "<<r.wall<<" "<<m.f
              <<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a
              <<" "<<r.relative<<" "<<r.mag<<" "<<r.off.edge<<" "<<r.off.q
              <<" "<<p.f<<" "<<p.x<<" "<<p.y<<" "<<p.z<<" "<<p.s<<" "<<p.a
              <<" "<<r.next.arrival<<" "<<r.next.contact<<"\n";
        }
    }
    stream.close();assert(stream);
    cout<<"prefixes "<<rows.size()<<" visits "<<sum.visited<<" allowed "<<sum.eligible<<" attempts "<<sum.tests
        <<" >"<<threshold<<" "<<sum.fast<<" off "<<sum.drops<<" low "<<sum.low<<" over-live "<<sum.liveFloor<<" west "<<sum.west<<"\n";
    for(auto& [k,c]:groups){
        auto [fl,edge,automatic]=k;
        cout<<fl<<" "<<edge<<" "<<automatic<<" "<<c.drops<<" low "<<c.low<<" over-live "<<c.liveFloor<<" west "<<c.west<<"\n";
    }
}
