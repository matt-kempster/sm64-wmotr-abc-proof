// Grounded routes after wall 1191, rejecting any push on 1041 or 1045.
#include "../late-1042/search/motion.h"
constexpr float speed=319.7767333984375f;
const M at1191{1358.294921875f,-2300.054443359375f,-6423.3779296875f,-speed,32706,1501};
const M at1201{-1468.10009765625f,-2849.848876953125f,-5324.58447265625f,speed+10,18402,1476};
struct Q {
    bool touched=false;
    int prev=0,pair=0;
    void step(int,float,float,float,int,float,float){prev=0;}
    void touch(int q,float r,int i,float,float,float){
        touched|=(i==1041||i==1045);
        if(prev==903 && q && r==50 && (i==1034||i==1038))pair=i;
        prev=q&&r==50?i:0;
    }
};
struct Best {
    long n=0;double d=1.e9;M b{},e{};
    int step=0,start=0,id=0;
    void add(double d1,M b1,M e1,int k,int t,int j,long count=1){
        n+=count;
        if(d1<d){d=d1;b=b1;e=e1;step=k;start=t;id=j;}
    }
};
struct Summary{
    long total=0;
    map<string,Best> stats;
    void merge(const Summary& s){
        total+=s.total;
        for(auto&[k,b]:s.stats)stats[k].add(b.d,b.b,b.e,b.step,b.start,b.id,b.n);
    }
    void show(){
        printf("starts %ld\n",total);
        for(auto&[k,b]:stats){
            printf("%s %ld %.7f row %d from %d",k.c_str(),b.n,b.d,b.id,b.start);
            b.b.print();printf(" end %d",b.step);b.e.print();puts("");
        }
        fflush(stdout);
    }
    void run(M b,int start=3671,int id=0,bool trace=false){
        ++total;
        M m=b;
        for(int k=start+1;k<=3686;k++){
            Q q;
            int w=frame(m,q);
            if(trace){printf("%d w %d skip %d pair %d",k,w,!q.touched,q.pair);m.print();puts("");}
            if(q.touched)break;
            auto rec=[&](string key,double d){stats[key].add(d,b,m,k,start,id);};
            if(q.pair){
                rec("pair",-m.s);
                if(w==-1&&m.x>=919&&m.s>0)rec("launch",-m.s);
            }
            if(w<0)break;
            if(m.s<0&&m.x>1200&&m.z>-5800&&k==3676)
                rec("entry",hypot(m.x-1560,m.z+5405));
            if(w!=1189&&w!=1190) continue;
            double d=hypot(m.x-1889.549,m.z+5818.741);
            int a=abs(int(s16(m.a+14048-(m.s<0?32768:0))));
            if(m.s<0){rec("negative",d);continue;}
            rec("exit",d);
            if(sn(m.a)>=0||cs(m.a)<=0)continue;
            rec("west",d);
            rec("angle",a);
            if(m.s>=312.7767333984375f){
                rec("fast",d);
                rec("fastAngle",a);
                if(d<110)rec("fastNear",a);
                if(k==3678)rec("time",d);
            }
        }
    }
};

// Grant a position on an earlier offset, keep the intervening reflections,
// then try the single supplied facing change on 3674.
void prior(int wallId,int timing,int scale){
    auto &p=ts[wallId];
    int lo=0,hi=0;
    if(wallId==1008){lo=-3590;hi=-3419;}
    else if(wallId==1205){lo=-4417;hi=-4136;}
    else if(wallId==1014){lo=-4526;hi=-3888;}
    else if(wallId==1201){lo=-5435;hi=-5160;}
    else assert(false);
    Summary total;
    #pragma omp parallel
    {
        Summary s;
        #pragma omp for schedule(dynamic,4)
        for(int z0=lo*scale;z0<=hi*scale;z0++)for(int a=19648;a<=19968;a+=4){
            float z=float(z0)/scale,x=(50-p.o-p.z*z)/p.x;
            int h=wallId==1008?22436-a:wallId==1205?a-2868:wallId==1014?27850-a:a;
            float v=(speed+(3671-timing))*(wallId==1008||wallId==1014?-1:1);
            M b{x,-1900,z,v,h,0};
            b.f=floorAt(b.x,b.y,b.z,b.y);
            if(!b.f||b.y> -2550||b.y< -3250)continue;
            ++s.total;
            M m=b;
            int stage=wallId==1008?0:wallId==1205?1:wallId==1014?2:3;
            for(int k=timing+1;k<=3674;k++){
                Q q;int w=frame(m,q);
                if(w<0||q.touched)break;
                auto add=[&](string key,double d){s.stats[key].add(d,b,m,k,timing,a);};
                if(w){
                    if(stage==0&&(w==1205||w==1195)){stage++;add("outer",k);}
                    else if(stage==1&&w==1014){stage++;add("inner",k);}
                    else if(stage==2&&(w==1201||w==1202)){
                        stage++;add("bend",hypot(m.x-at1201.x,m.z-at1201.z));
                    }
                    else if(stage==3&&(w==1191||w==1192)){stage++;add("turn",k);}
                    else break;
                }
                if(k!=3674||stage!=4)continue;
                double d=hypot(m.x-1578.63659668,m.z+5379.40185547);
                add("early",d);
                if(d>50)continue;
                for(int j=-7520;j<=-7296;j+=16)for(int f:{j,j+14,j+15}){
                    M u=m; u.a=f;
                    Q watch;
                    if(frame(u,watch)||frame(u,watch)!=1189)continue;
                    if(frame(u,watch)||frame(u,watch)||frame(u,watch))continue;
                    if(frame(u,watch)==-1&&watch.pair&&u.x>=919&&!watch.touched){
                        if(!s.stats.count("hit")){
                            #pragma omp critical
                            {printf("hit %d %d",a,f);b.print();m.print();u.print();puts("");}
                        }
                        add("hit",d);
                    }
                }
            }
        }
        #pragma omp critical
        total.merge(s);
    }
    total.show();
}

// A supplied approach one movement before 1008/1009. Stop on a wrong turn.
void before(int target,int scale){
    Summary all;
    bool from1135=target<0;
    int start=from1135?-target:3650;
    int low=from1135?14240:-3610*scale,high=from1135?14560:-3420*scale;
    int left=from1135?-6550:-1870,right=from1135?-5750:-1610;
    #pragma omp parallel
    {
        Summary s;
        #pragma omp for schedule(dynamic,1)
        for(int z0=low;z0<=high;z0++)for(int x0=left*scale;x0<=right*scale;x0++){
            int aim=from1135?z0+5390:target;
            M b{float(x0)/scale,-1900,float(z0)/scale,speed+(3671-start),aim-5390,0};
            if(from1135)b.z=(50-ts[1135].o-ts[1135].x*b.x)/ts[1135].z;
            b.f=floorAt(b.x,b.y,b.z,b.y);
            if(!b.f||b.y> -2850||b.y< (from1135?-3860:-3250))continue;
            ++s.total;
            M m=b;
            for(int k=start+1;k<=3674;k++){
                Q q;int w=frame(m,q);
                if(w<0||q.touched)break;
                auto record=[&](string key,double d){s.stats[key].add(d,b,m,k,start,aim);};
                if(k==3650&&!w)record("approach",hypot(m.x+1753,m.z+3513));
                if(k==3651){
                    if(w!=1008&&w!=1009)break;
                    record("first",m.x);
                }else if(k==3654){
                    if(w!=1205&&w!=1195)break;
                    record("outer",m.z);
                }else if(k==3657){
                    if(w!=1014)break;
                    record("inner",m.z);
                }else if(k==3661){
                    if(w!=1201&&w!=1202)break;
                    assert(m.a==aim);
                    record("bend",hypot(m.x-at1201.x,m.z-at1201.z));
                }else if(k==3671){
                    if(w!=1191&&w!=1192)break;
                    record("turn",m.x);
                }else if(w)break;
                if(k!=3674)continue;
                double d=hypot(m.x-1578.63659668,m.z+5379.40185547);
                record("early",d);
                if(d>40)continue;
                for(int f:{-7408,-7394,-7393,-7424,-7410,-7409,-7392,-7378,-7377}){
                    M u=m;u.a=f;
                    Q watch;
                    if(frame(u,watch)||frame(u,watch)!=1189)continue;
                    if(frame(u,watch)||frame(u,watch)||frame(u,watch))continue;
                    if(frame(u,watch)==-1&&watch.pair&&u.x>=919&&!watch.touched){
                        string name=to_string(f);
                        if(!s.stats.count(name)){
                            #pragma omp critical
                            {printf("hit %d %d",aim,f);b.print();m.print();u.print();puts("");}
                        }
                        record(name,d);
                    }
                }
            }
        }
        #pragma omp critical
        all.merge(s);
    }
    all.show();
}

// Try a single supplied approach angle earlier on row 146. Separately
// allow an X change with the matching floor information at 3636.
void arrival(){
    M b{-5782.5517578125f,-4587,6475,-383.7767333984375f,0,1795};
    Summary s;
    for(int t=3608;t<=3636;t++){
        if(frame(b)<0)return;
        if(t<3614)continue;
        for(int j=0;j<=(t==3636?800:0);j++)for(int a=954;a<=1274;a++){
            M q=b;q.a=a;
            if(j){
                q.x-=j*.5f;q.y=-1900;q.f=floorAt(q.x,q.y,q.z,q.y);
                if(q.y> -3500||q.y< -3900)continue;
            }
            s.total++;
            M m=q;
            for(int k=t+1;k<=3674;k++){
                Q e;int w=frame(m,e);
                if(w<0||e.touched)break;
                auto add=[&](string key,double d){s.stats[key].add(d,q,m,k,t,a);};
                if(k==3637&&(w==1135||w==1136)){
                    if(!j)add("same",hypot(m.x+6017,m.z+4196.24561));
                }else if(k==3651&&(w==1008||w==1009)){}
                else if(k==3654&&(w==1205||w==1195)){}
                else if(k==3657&&w==1014){}
                else if(k==3661&&(w==1201||w==1202)){}
                else if(k==3671&&(w==1191||w==1192)){}
                else if(w||k==3637||k==3651||k==3654||k==3657||k==3661||k==3671)break;
                if(k!=3674)continue;
                add(j?"arrived":"fixed",hypot(m.x-1578.636,m.z+5379.402));
                if(!j)printf("fixed %d %d %d %.8f %.8f\n",t,a,m.a,m.x,m.z);
                for(int f:{-7408,-7394,-7393,-7424,-7410,-7409,-7392,-7378,-7377}){
                    M u=m;u.a=f;Q watch;
                    if(frame(u,watch)||frame(u,watch)!=1189)continue;
                    if(frame(u,watch)||frame(u,watch)||frame(u,watch))continue;
                    if(frame(u,watch)==-1&&watch.pair&&u.x>=919&&!watch.touched)add(to_string(f),j*.5);
                }
            }
        }
    }
    s.show();
}
int main(int argc,char**argv){
    init();
    if(argc==2&&string(argv[1])=="arrival"){arrival();return 0;}
    if(argc==3){before(stoi(argv[1]),stoi(argv[2]));return 0;}
    if(argc==4){prior(stoi(argv[1]),stoi(argv[2]),stoi(argv[3]));return 0;}
    if(argc==5){
        M b{stof(argv[1]),-1900,stof(argv[2]),stof(argv[3]),stoi(argv[4]),0};
        b.f=floorAt(b.x,b.y,b.z,b.y);
        Summary s;s.run(b,3671,0,true);return 0;
    }
    if(argc==1){
        for(int sign:{-1,1}){
            Summary s;
            for(int a=-32768;a<=32767;a++){
                M m=at1191;m.s=sign*speed;m.a=a;s.run(m);
            }
            s.show();
        }
        return 0;
    }
    if(string(argv[1])=="earlier"){
        Summary s;
        for(int h=18000;h<24100;h++){
            M m=at1201;m.a=h;int seen=0;
            for(int t=3662;t<3678;t++){
                Q q;int w=frame(m,q);
                if(w<0||q.touched)break;
                if(w==1191||w==1192)seen=w;
                if(!seen||m.s>0||t<3672||m.x<1100||m.x>2000||m.z<-6000||m.z>-4700)continue;
                for(int a=-8000;a<=-7200;a+=2){M b=m;b.a=a;s.run(b,t,h);}
            }
        }
        s.show();return 0;
    }
    int sign=stoi(argv[1]);
    auto &p=ts[1191];
    Summary all;
    #pragma omp parallel
    {
        Summary s;
        #pragma omp for schedule(dynamic,1)
        for(int i=999;i<=1683;i++){
            float x=i,z=(50-p.o-p.x*x)/p.z;
            M b{x,-1900,z,sign*speed,0,0};
            b.f=floorAt(x,b.y,z,b.y);
            if(!b.f||b.y< -2450||b.y> -2100)continue;
            for(int a=-32768;a<32768;a+=8){
                int delta=abs(int(s16(p.ang-a)));
                if((sign>0?delta:32768-delta)>=10922)continue;
                b.a=a;s.run(b);
            }
        }
        #pragma omp critical
        all.merge(s);
    }
    all.show();
}
