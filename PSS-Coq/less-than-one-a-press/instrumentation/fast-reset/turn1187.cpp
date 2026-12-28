// Grounded reroutes, screening against the +307.640472 / -14216 finish.
// A pass here still needs controller access to the first slide.
#include "return_bank.h"
#define PSS_RELAUNCH_MESH_LIBRARY
#include "relaunch_mesh.cpp"
#include "first_slide.h"

int gap(int a){return abs(int(s16(a+14216)));}
bool pair78(int w){return w==1187||w==1188;}
// ReturnAir.budget with 30 steps and 512 allowed final discrepancy.
// Apply a separate absolute 512 per airborne step.
int room(float v){
    return 512+min(30*512,(int)floor(256*(double(v)+34.8-307.640472412109375)));
}
struct Rank {
    long long count=0;
    double best=1e12;
    string example;
};
struct Results {
    map<string,Rank> data;
    void combine(Results& other){
        for(auto& [k,x]:other.data){
            auto& p=data[k];p.count+=x.count;
            if(x.best<p.best){p.best=x.best;p.example=x.example;}
        }
    }
    void show(){
        for(auto &[k,r]:data)cout<<k<<" "<<r.count<<" "<<setprecision(10)<<r.best<<" "<<r.example<<"\n";
    }
};
void run(Results& out,const Record& r,int count,bool trace=false){
    M m=r.m;
    int prev=0,w=0,turns[80]={},used=0;
    bool hit=false;
    for(int t=1;t<=120 && abs(m.s)>299;t++){
        int before=m.a;
        int u=frame(m);
        if(trace && (u||m.x>800)){
            printf("%d %d ",t,u);m.print();puts("");
        }
        if(u<-1)break;
        auto keep=[&](const string& name,double cost,int d=0,float mag=0,const Exit* off=nullptr){
            auto& z=out.data[name];z.count++;
            if(z.best<=cost)return;
            z.best=cost;
            ostringstream a;a<<setprecision(10)<<r.src<<" "<<r.id<<" "<<r.m.x<<" "<<r.m.s
             <<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f
             <<" "<<before<<" "<<d<<" "<<mag<<" initZyaw "<<r.m.z<<" "<<r.m.a;
            if(off)a<<" "<<off->edge<<" "<<off->end.f<<" "<<off->end.x<<" "<<off->end.y<<" "<<off->end.z<<" "<<off->end.s<<" "<<off->end.a;
            a<<" walls";for(int i=0;i<used;++i)a<<" "<<turns[i];
            z.example=a.str();
        };
        if(u<0){
            if(m.s>303 && pair78(w))keep("fall.after78",gap(m.a));
            break;
        }
        if(u){
            prev=w; w=u;hit|=pair78(u);
            if(used<80)turns[used++]=u;
            if(pair78(u)){
                keep("turn."+to_string(u)+(m.s>0?".pos":".neg"),gap(m.a));
                if(m.s>0)keep("via."+to_string(prev),gap(m.a));
            }
        }
        if(m.s<=299 || m.y< -2400 || m.x< -900 || m.z> -1200)continue;
        Entry e{};M& p=e.input;p=m;
        wall(p.x,p.y+60,p.z,50,0);wall(p.x,p.y+30,p.z,24,0);
        float h;p.f=floorAt(p.x,p.y,p.z,h);
        if(!live(p.f))continue;
        auto& floor=ts[p.f];
        if(floor.y>=.9998477f)continue;
        bool down=abs(int(s16(floor.ang-p.a)))<16384;
        string key=pair78(w)?"78":hit?"later":"other";
        if(pair78(w)&&p.s>303)keep("positive78."+to_string(p.f),gap(p.a));
        if(!down)continue;
        keep("down."+key,gap(p.a));
        // Even with the full 512 alignment and full airborne turn budget.
        if(gap(p.a)>512*32)continue;
        e.x=p.x;e.z=p.z;
        bool gate=false,drop=false;
        for(int j=-1;j<count*2;j++){
            int d=j<0?0:(j%count)*(65536/count);
            float mag=j<0?0.f:j<count?1.f:.5f;
            Motion a=slide303(p,d,mag);
            if(a.s<=303 || gap(a.yaw)>room(a.s))continue;
            if(!gate){
                keep("gate."+key,gap(p.a));
                keep("gate.floor."+to_string(p.f),-a.s);
                gate=true;
            }
            Contacts c; Exit off;
            if(!roll(e,a,c,off))continue;
            if(!drop){keep("takeoff."+key,-a.s,d,mag,&off);drop=true;}
            keep("launch."+to_string(off.edge),gap(a.yaw),d,mag,&off);
            Follow next=follow(off.end);
            if(next.arrival)keep("over-live."+key,-a.s,d,mag,&off);
        }
    }
}
// Check which ordered turn first departs from the five-wall requirement.
// Positions are independent of low yaw bits in between reflections, but a
// glancing test still compares the exact signed yaw, so retain all sixty.
void prefix(Results& out,const Record& r){
    M m=r.m;
    vector<int> seen;
    for(int t=1;t<=100;t++){
        int w=frame(m);
        if(w==0)continue;
        bool ok=false;
        switch(seen.size()){
            case 0:ok=w==1135||w==1136;break;
            case 1:ok=w==1008||w==1009;break;
            case 2:ok=w==1199||w==1200;break;
            case 3:ok=w==1193||w==1194;break;
            case 4:ok=pair78(w);break;
        }
        if(!ok||seen.size()==4){
            string tag=ok?"all":to_string(seen.size())+"."+to_string(w);
            auto& z=out.data[tag];z.count++;
            if(-abs(m.s)<z.best){
                z.best=-abs(m.s);
                ostringstream a;a<<setprecision(10)<<r.id<<" "<<r.m.x<<" "<<r.m.z<<" "
                  <<r.m.a<<" "<<t<<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a;
                for(int j:seen)a<<" "<<j;
                z.example=a.str();
            }
            return;
        }
        seen.push_back(w);
    }
    out.data["timeout"].count++;
}

// Relax the first-person block on the input after the controller turns on 1188.
void example(){
    M m={-6658.05322265625f,-4564.154296875f,3828.719482421875f,-361.88385009765625f,-6653,778};
    for(int n=3628;n<=3696;n++){
        int w=frame(m);assert(w>=0);
        if(n==3690)assert(w==1188 && m.a==-9711 && m.s==298.88385009765625f);
        if(n<3690 || m.s<=0)continue;
        Entry e{};M& p=e.input;p=m;
        wall(p.x,p.y+60,p.z,50,0);wall(p.x,p.y+30,p.z,24,0);
        float h;p.f=floorAt(p.x,p.y,p.z,h);assert(live(p.f));
        e.x=p.x;e.z=p.z;
        int slope=ts[p.f].ang;
        cout<<n<<" "<<p.f<<" face "<<p.a<<" slope "<<slope;
        if(abs(int(s16(p.a-slope)))>=16384){cout<<" stomach\n";continue;}
        float hi=0;int drops=0;
        for(int j=-1;j<4096*8;j++){
            Motion a=slide303(p,j<0?0:(j%4096)*16,j<0?0.f:(1+j/4096)/8.f);
            Contacts c;Exit off;
            hi=max(hi,a.s);drops+=roll(e,a,c,off);
        }
        cout<<" best "<<setprecision(10)<<hi<<" off "<<drops<<endl;
    }
}
int main(int argc,char**argv){
    if(argc<3)return 2;
    init();indexCeilings();regression();assert(room(304.25f)==8552);
    string mode=argv[1];int bins=stoi(argv[2]);assert(bins>0&&65536%bins==0);
    Results total;
    if(mode=="example"){example();return 0;}
    if(mode=="mouth"&&argc<4)return 2;
    if(mode=="trace"&&argc==5){
        run(total,{0,0,0,"trace",{stof(argv[3]),-4587,6475,stof(argv[4]),0,1795}},bins,true);
        return 0;
    }
    vector<Record> rows;
    if(mode=="archive")rows=readStarts();
    else if((mode=="file"||mode=="window")&&argc==4){
        ifstream in(argv[3]);assert(in);
        Record r{};r.src="controller";auto& m=r.m;
        while(in>>r.id>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f)rows.push_back(r);
    }else if(mode!="grid"&&mode!="mouth"&&mode!="strip")return 2;
    if(mode=="strip"&&argc<4)return 2;
    // Grid is a relaxation of the rear wall reset, not a controller bank.
    const int n=mode=="grid"?321*4921:mode=="strip"?244*86*60:
                mode=="mouth"?stoi(argv[3]):int(rows.size());
    cout<<"starting rows "<<n<<endl;
    #pragma omp parallel
    {
        Results local;
        #pragma omp for schedule(dynamic,256)
        for(int i=0;i<n;i++){
            if(mode=="strip"){
                float x=-6870+(i%244)*4,z=3730+((i/244)%86)*4;
                float y;int f=floorAt(x,-4587,z,y);
                if(!live(f)){local.data["unsupported"].count++;continue;}
                prefix(local,{i,0,0,"strip",{x,y,z,stof(argv[3]),956+i/(244*86),f}});
            }else if(mode=="window"){
                prefix(local,rows[i]);
            }else if(mode=="grid"){
                M m={-6970+(i%4921)*.25f,-4587,6475,-384.f+(i/4921)/32.f,0,1795};
                run(local,{i,0,0,"grid",m},bins);
            }else if(mode=="mouth"){
                // Relaxed entry to floor 778/782 before the first chute turn.
                uint32_t seed=i+1;
                auto pick=[&](unsigned n){
                    seed+=0x9e3779b9u;unsigned z=seed;
                    z=(z^(z>>16))*0x85ebca6bu;z=(z^(z>>13))*0xc2b2ae35u;
                    return (z^(z>>16))%n;
                };
                float x=-6870+pick(975*32)/32.f,z=3730+pick(340*32)/32.f;
                int yaw=int(pick(17001))-8500;
                float y;int f=floorAt(x,-4587,z,y);
                if(!live(f))continue;
                float s=argc>4?stof(argv[4]):-361.88385009765625f;
                run(local,{i,0,0,"mouth",{x,y,z,s,yaw,f}},bins);
            }else run(local,rows[i],bins);
        }
        #pragma omp critical
        total.combine(local);
    }
    total.show();
}
