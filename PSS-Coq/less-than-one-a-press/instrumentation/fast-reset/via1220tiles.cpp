// Resample every 1220 box with each of the 83 retained schedules.
#define PSS_VIA1220_LIBRARY
#include "via1220.cpp"
int main(int argc,char**argv){
    using namespace via;
    assert(argc==2);
    setup();indexCeilings();
    ifstream in(argv[1]);string row;
    assert(getline(in,row));
    vector<Schedule> rows;
    while(getline(in,row)){
        replace(row.begin(),row.end(),',',' ');
        istringstream ss(row);
        int id,q,t,yaw,j; float y,e,xr,yr,zr,sr;double cap,turn;
        Schedule p{};
        assert(ss>>id>>p.x>>y>>p.z>>p.s>>p.a>>p.d>>q>>e>>t>>xr>>yr>>zr>>sr>>yaw>>j>>cap>>turn);
        assert(t==40);
        for(int i=0;i<t;i++)assert(ss>>p.angles[i]);
        Trial a;assert(run(p,a)&&a.rebound.m.x==xr&&a.rebound.m.z==zr&&a.rebound.t==t);
        rows.push_back(p);
    }
    assert(rows.size()==83);
    Counts::heading(stdout); Counts all;
    #pragma omp parallel for ordered schedule(static) num_threads(2)
    for(int k=0;k<8;k++){
        mt19937 rng(11220+k);
        int xl=k<4?1456:1512,xh=k<4?1512:1608,zl=-1913+96*(k%4),zh=zl+96;
        Counts count;
        for(auto &seed:rows)for(int j=0;j<1024;j++){
            Schedule p=change(seed,rng);
            p.x=xl+(1+rng()%(16*(xh-xl)-1))/16.f;
            p.z=zl+(1+rng()%(16*(zh-zl)-1))/16.f;
            Trial a;
            run(p,a,&count);
        }
        #pragma omp ordered
        {
            count.print(stdout,k);
            all.merge(count);
        }
    }
    all.print(stdout,8);
}
