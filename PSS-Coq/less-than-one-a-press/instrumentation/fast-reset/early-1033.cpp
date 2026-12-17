// Static freefall filter following the ten saved controller batches.
// JP replay is needed for ceiling, ledge and actual input behavior.
#include "../late-1042/search/motion.h"
struct Watch {
    int last=0,pair=0,floor=0;
    void step(int,float,float,float,int f,float,float){floor=f;last=0;}
    void touch(int q,float r,int w,float,float,float) {
        if(q&&r==50&&last==903&&(w==1034||w==1038))pair=w;
        last=q&&r==50?w:0;
    }
};
struct Flight {
    int ticks=0,q=0,last=0,pair=0,brushed=0;
    float height=99999, miss=1e9;
    int closestTick=0,closestQ=0;
    M closest{};
    void touch(int,float r,int w,float,float,float){
        if(r==50&&last==903&&(w==1034||w==1038))pair=w;
        last=w;
    }
    int trace(M &m,int a,int b,int end=30,float vy=0){
        for(int k=1;k<=end;k++){
            ticks=k;
            last=0;wall(m.x,m.y+60,m.z,50,0,*this);
            last=0;wall(m.x,m.y+30,m.z,24,0,*this);
            int angle=k<=3?a:b;
            m.s+=m.s<0?.35f:-.35f;
            float side=0;
            if(angle>=0){m.s+=cs(angle)*1.5f;side=sn(angle)*10.f;}
            m.s+=m.s<0?2.f:-1.f;
            float vx=m.s*sn(m.a)+side*cs(m.a), vz=m.s*cs(m.a)-side*sn(m.a);
            bool knock=false;
            for(q=1;q<=4;q++){
                m.x+=vx*.25f;m.y+=vy*.25f;m.z+=vz*.25f;
                last=0;int up=wall(m.x,m.y+150,m.z,50,q,*this);
                last=0;wall(m.x,m.y+30,m.z,50,q,*this);
                float h=0;
                m.f=floorAt(m.x,m.y,m.z,h);
                if(!m.f)return -1;
                float dx=m.x-919,dy=m.y+2267,dz=m.z+5544;
                float d=dx*dx+dy*dy+dz*dz;
                if(d<miss){miss=d;closest=m;closestTick=ticks;closestQ=q;}
                if(m.f==1033){brushed++;height=min(height,m.y-h);}
                if(m.y<=h){m.y=h;return m.f;}
                if(up&&abs(int(s16(ts[up].ang-m.a)))>0x6000)knock=true;
            }
            if(knock)return -2;
            if(m.y<-2437)return -3;
            vy=max(-75.f,vy-4.f);
        }
        return 0;
    }
};
#ifndef EARLY_PREPARED
int starts=0,drops=0,used=0,fast=0,groundPairs=0;
struct Row{M m;int k,id,f;string file;};
vector<Row> points;
void run(string name,int id,M m,int start){
    starts++;
    for(int k=start+1;k<=3795 && fabs(m.s)>=240;k++){
        Watch f;
        int w=frame(m,f);
        if(f.pair)groundPairs++;
        if(w==-1){
            drops++;
            if(m.y>=-2437){
                used++;if(fabs(m.s)>=300)fast++;
                points.push_back({m,k,id,f.floor,name});
            }
        }
        if(w<0)break;
    }
}
map<pair<string,bool>,pair<float,string>> best;
void scan(){
    long long trials=0,high=0,probes=0,lands=0,pairs=0,neighbors=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:trials,high,probes,lands,pairs,neighbors)
    for(size_t i=0;i<points.size();i++){
        auto &p=points[i];
        for(int a=-8192;a<=57344;a+=8192)for(int b=-8192;b<=57344;b+=8192){
            Flight tr; M m=p.m;
            int w=tr.trace(m,a,b);
            trials++;if(fabs(p.m.s)>=300)high++;
            if(tr.brushed)probes++;
            if(tr.miss<1e9){
                #pragma omp critical
                {
                    auto &cur=best[{p.file,abs(tr.closest.s)>=300}];
                    if(cur.second.empty()||tr.miss<cur.first){
                        ostringstream o;
                        o<<setprecision(10)<<p.file<<" "<<p.id<<" "<<p.k<<" "<<a<<" "<<b<<" "<<tr.closestTick<<" "<<tr.closestQ;
                        auto &c=tr.closest;
                        o<<" "<<c.x<<" "<<c.y<<" "<<c.z<<" "<<c.s<<" "<<c.a<<" "<<c.f;
                        cur={tr.miss,o.str()};
                    }
                }
            }
            if(w==1033)lands++;
            if(tr.pair)pairs++;
            if(w==1023||w==1028||w==1032||w==1036)neighbors++;
            if(tr.brushed||tr.pair||w==1023||w==1028||w==1032||w==1036){
                #pragma omp critical
                {
                cout<<"candidate "<<p.file<<" "<<p.id<<" "<<p.k<<" "<<p.f<<" "<<a<<" "<<b<<" "<<w<<" "<<tr.pair<<" "<<tr.height<<" "<<tr.ticks<<" "<<tr.q;
                p.m.print();m.print();cout<<"\n";
                }
            }
        }
    }
    for(auto &e:best)cout<<"nearest "<<e.first.second<<" "<<sqrt(e.second.first)<<" "<<e.second.second<<"\n";
    cerr<<"starts "<<starts<<" ground pairs "<<groundPairs<<" drops "<<drops<<" used "<<used<<" fast "<<fast
        <<" trials "<<trials<<" high "<<high<<" probes "<<probes<<" lands "<<lands<<" pairs "<<pairs<<" neighbors "<<neighbors<<endl;
}
int main(int argc,char** argv){
    init();
    for(int slot=1;slot<argc;slot++){
        string file=argv[slot];
        ifstream source(file);
        assert(source.good());
        string row,name;
        int i=0;
        while(getline(source,row)){
            istringstream s(row);
            M m{};
            int id,j,x,y,u,v,n;
            if(file.find("combined")!=string::npos){
                s>>x>>y>>j>>u>>v>>m.x>>m.y>>m.z>>m.s;
                n=3611;
            }else if(file.find("/triple")!=string::npos || file.find("/walk")!=string::npos){
                s>>id>>x>>y>>j>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
                n=3613;
            }else{
                s>>id>>name>>j>>x>>y>>u>>v>>n>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f;
            }
            assert(s && (m.s==0 || fabs(m.s)>300));
            run(file,++i,m,n);
        }

        cerr<<"batch "<<file<<" "<<i<<endl;
    }
    scan();
}
#else

struct Totals {
    unsigned long long checked=0,depart=0,over=0,land=0,fast=0;
    float best=0, bestvx=1000;
    string sample,west;
};
map<int,Totals> sums;

void trial(M m,int a,int b,int family) {
    auto &stat=sums[family];
    stat.checked++;
    M from=m;
    Watch watch;
    if(frame(m,watch)!=-1)return;
    stat.depart++;
    M f=m;
    Flight t;
    int land=t.trace(m,a,b,48);
    if(t.brushed)stat.over++;
    if(land==1033){
        stat.land++;
        if(abs(m.s)>=306)stat.fast++;
        ostringstream s;
        s<<setprecision(10)<<family<<" "<<a<<" "<<b<<" "<<t.ticks<<" "<<t.q<<" "<<(watch.pair?watch.pair:t.pair);
        for(auto &r:{from,f,m})s<<" "<<r.x<<" "<<r.y<<" "<<r.z<<" "<<r.s<<" "<<r.a<<" "<<r.f;
        if(abs(m.s)>stat.best){stat.best=abs(m.s);stat.sample=s.str();}
        float vx=m.s*sn(m.a);
        if(vx<stat.bestvx){stat.bestvx=vx;stat.west=s.str();}
        if(abs(m.s)>=300)cout<<s.str()<<"\n";
    }
}

int main(){
    init();
    for(int z=-2450;z<=4600;z+=16){
        float y=0;
        int f=floorAt(1458,0,z,y);
        if(!f||y<=-2440||y>=-650)continue;
        for(int speed:{285,300,310,320,330,340,350,360,370,380})
        for(int s:{-speed,speed})
        for(int a=-32640;a<=-31232;a+=64)
        for(int rel:{-8192,0,16384,32768,49152})
            trial(M{1458,y,float(z),float(s+((s>0)?1:-1)),s16(a+(s<0?32768:0)),f},rel,rel,1);
    }
    for(int f:{1173,1174,1175,1176,1177,1178,1036,1023,1040,1039,
               1500,1501,1502,1503,1504,1506,1507,1508,1509,1510,1511,1512,1515,1516}){
        auto &t=ts[f];
        for(int i=0;i<=24;i++)for(int j=0;j+i<=24;j++){
            int k=24-i-j;
            float x=(i*t.v[0].x+j*t.v[1].x+k*t.v[2].x)/24.f;
            float z=(i*t.v[0].z+j*t.v[1].z+k*t.v[2].z)/24.f;
            float h=t.floor(int(x),int(z)),y;
            if(floorAt(x,h,z,y)!=f)continue;
            bool road=f>=1500;
            int aim=road?angle(-5580-z,917-x):angle(-5670-z,845-x);
            int limit=road?4096:2048;
            for(int s:{-345,-315,305,315,345})
            for(int da=-limit;da<=limit;da+=road?64:128)
            for(int rel:{-8192,0,16384,32768,49152})if(!road||rel<=0)
                trial(M{x,y,z,float(s+((s>0)?1:-1)),s16(aim+da+(s<0?32768:0)),f},rel,rel,f);
        }
    }
    for(auto &[f,v]:sums){
        cerr<<f<<" "<<v.checked<<" "<<v.depart<<" "<<v.over<<" "<<v.land<<" "<<v.fast<<" "<<v.best<<" "<<v.bestvx<<"\n";
        if(v.land)cerr<<v.sample<<"\n"<<v.west<<"\n";
    }
}
#endif
