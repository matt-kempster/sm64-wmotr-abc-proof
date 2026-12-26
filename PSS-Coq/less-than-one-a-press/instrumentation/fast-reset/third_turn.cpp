// The shared JP ground model supplies wall order, ordinary turns and the last walk.
// Continue every qualifying visit at 1188 separately. Do not count a push as a turn.
#define main unused_scanner
#include "rory_approach.cpp"
#undef main

struct Stats {
    int visits=0,paired=0,drops=0,other=0,stops=0,truncated=0;
    int endface=0,post=0,turns=0,upper=0,band=0,range=0,side=0;
    int lowYaw=32768,highYaw=-32768;
    float smallestX=1e6f,nearestZ=1e6f,farthestZ=-1e6f,fastest=0;
    void print(){
        cout<<setprecision(10)<<"1188 "<<visits<<" after1193 "<<paired<<" drops "<<drops
            <<" other turns "<<other<<" stops "<<stops<<" timeouts "<<truncated
            <<"\n894 pushes "<<endface<<" 1690 pushes "<<post<<" target turns "<<turns
            <<"\ntravel yaw "<<lowYaw<<".."<<highYaw<<" fastest drop "<<fastest
            <<"\nupper queries near corner "<<upper<<" in Z band "<<band
            <<" min X "<<smallestX<<" matching local bound "<<range
            <<"\nwest of edge "<<side<<" least Z "<<nearestZ<<" greatest Z "<<farthestZ<<"\n";
    }
};

struct Inspect {
    Stats &r;
    M &m;
    bool paired,show;
    int t;
    void touch(int q,float radius,int id,float x,float z,float y){
        r.endface+=id==894;
        r.post+=id==1690;
    }
    void step(int q,float x,float y,float z,int fl,float vx,float vz){
        if(!paired||z < -3050||y < -2100)return;
        wall(x,y+30,z,24,q); // local copies right before the upper query
        r.upper++;
        if(show)printf("  %d.%d oldXZ=(%.6f,%.6f) upperXZ=(%.6f,%.6f) floor=%d\n",
                      t,q,m.x,m.z,x,z,fl);
        if(z>=-2860.01f&&z<=-2759.99f){
            r.band++;
            r.smallestX=min(r.smallestX,x);
            double d=double(m.s)*ts[fl].y*.25;
            if(fabs(d)>=58&&fabs(d)<=100&&m.x>=1455&&x>=m.x+d*sn(m.a)-.5&&
                    fabs(z-m.z-d*cs(m.a))<=.5&&
                    (m.x>=1505||m.z<=-2961||m.z>=-2810))r.range++;
        }
        if(x>=1354&&x<=1456){
            r.side++;
            r.nearestZ=min(r.nearestZ,z);
            r.farthestZ=max(r.farthestZ,z);
        }
    }
};

void follow(const Seed& b,int start,M m,bool paired,Stats& r,bool archive){
    r.visits++;
    if(paired){
        r.paired++;
        int yaw=s16((m.a&~15)+(m.s<0?32768:0));
        r.lowYaw=min(r.lowYaw,yaw); r.highYaw=max(r.highYaw,yaw);
    }
    bool show=!archive&&paired&&((b.batch==3602&&b.id==80)||(b.batch==3604&&b.id==1));
    if(show){printf("case %d %d leaves 1188 on %d",b.batch,b.id,start);m.print();puts("");}
    for(int t=start+1;t<=start+32;++t){
        Inspect p{r,m,paired,show,t};
        int w=frame(m,p);
        if(w==894||w==1690)r.turns++;
        if(!w)continue;
        if(paired){
            if(w==-1){r.drops++; r.fastest=max(r.fastest,fabsf(m.s));}
            else if(w==1049)r.other++;
            else r.stops++;
        }
        return;
    }
    if(paired)r.truncated++;
}

struct Later {
    bool a=false,b=false;
    void touch(int,float,int id,float,float,float){a|=id==894;b|=id==1690;}
    void step(int,float,float,float,int,float,float){}
};

int main(int argc,char**argv){
    init(); vector<Seed> seeds; Stats r;
    if(argc==1)seeds=inputs();
    else {
        ifstream src(argv[1]); Seed b;
        while(src>>b.batch>>b.id>>b.t>>b.m.x>>b.m.y>>b.m.z>>b.m.s>>b.m.a>>b.m.f)
            seeds.push_back(b);
        assert(!seeds.empty());
    }
    int passes=0,a=0,bCount=0,turns=0,falls=0,stays=0;
    #pragma omp parallel for schedule(dynamic,128) reduction(+:passes,a,bCount,turns,falls,stays)
    for(int j=0;j<int(seeds.size());j++){
        const auto &b=seeds[j]; M m=b.m; int last=0;
        bool seen=false; Later p; int bend=0,first=0;
        for(int t=b.t+1;t<=3795&&fabsf(m.s)>=240;t++){
            M prev=m;
            int w=seen?frame(m,p):frame(m);
            if((p.a||p.b)&&!first){
                first=t;
                assert(last==890);
                if(p.a){assert(w==-1||w==0);falls+=w==-1;stays+=w==0;}
                if(p.b)assert(w==-1);
                #pragma omp critical
                {
                    cerr<<setprecision(10)<<"later "<<b.batch<<" "<<b.id<<" "<<bend<<" "<<t<<" "<<last<<" "<<w<<" "
                        <<p.a<<" "<<p.b<<" "<<prev.x<<" "<<prev.y<<" "<<prev.z<<" "<<prev.s<<" "<<prev.a
                        <<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f<<"\n";
                }
            }
            if(seen&&(w==894||w==1690))turns++;
            if(w<0)break;
            if(w==1188){
                seen=true; bend=t;
                #pragma omp critical
                follow(b,t,m,last==1193,r,argc==1);
            }
            if(w>0)last=w;
        }
        passes+=seen; a+=p.a; bCount+=p.b;
    }
    cout<<"starts "<<seeds.size()<<"\n"; r.print();
    cout<<"runs through 1188 "<<passes<<" later pushes (runs) "<<a<<" "<<bCount<<" turns "<<turns<<"\n";
    assert(!r.endface&&!r.post&&!r.turns&&!r.stops&&!r.truncated);
    if(argc==1){
        assert(seeds.size()==1381711&&r.visits==188049&&r.paired==44741);
        assert(r.drops==44733&&r.other==8);
        assert(r.band==65083 && r.range==r.band && r.smallestX>1476);
        assert(passes==183781&&a==2592&&bCount==8&&turns==0);
        assert(falls==2548&&stays==44);
        cout<<"894 immediate drops "<<falls<<" stay "<<stays<<"\n";
    } else {
        assert(seeds.size()==161&&r.visits==110&&r.paired==96&&r.drops==96);
    }
}
