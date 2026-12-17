// Static search for westward turns along the 1177 rail.
#include "../late-1042/search/motion.h"
struct Events {
   bool outer=false;
   int pair=0;
   void step(int,float,float,float,int,float,float){outer=false;}
   void touch(int q,float r,int w,float,float,float){
      if(q&&r==50&&outer&&(w==1034||w==1038))pair=w;
      outer=q&&r==50&&w==903;
   }
};
struct Row {string path; int id,k;M m;int last;};
struct Entry {double val=-1e12;long n=0;string line;};
map<string,Entry> stats;
vector<Row> ramps,exits,cuts;
map<pair<int,int>,int> bins;
set<tuple<float,float,float,float,int>> seen;
void run(string path,int id,M m,int start){
  int last=0,prev=0;
  for(int k=start+1;k<=3770 && fabs(m.s)>255;k++){
    Events t;
    int w=frame(m,t);
    if(t.pair)cout<<"pair "<<path<<" "<<id<<" "<<k<<" "<<t.pair<<endl;
    if(w<0)break;
    if(w>0){prev=last;last=w;}
    if(id==6249&&path.find("air1044/starts")!=string::npos&&k>=3652&&k<=3674)
        cuts.push_back({path,id,k,m,last});
    auto take=[&](string name,double value){
       auto &s=stats[name];
       s.n++;
       if(value>s.val){
            s.val=value;
            ostringstream h;
            h<<setprecision(10)<<path<<" "<<id<<" "<<k<<" "<<prev<<":"<<last
             <<" "<<m.x<<" "<<m.y<<" "<<m.z<<" "<<m.s<<" "<<m.a<<" "<<m.f;
            s.line=h.str();
       }
    };
    constexpr float needed=314.691986083984375f;
    double d=hypot(m.x-1515.711181640625,m.z+5382.08447265625);
    if(d<2000){
        take("entry",-d);
        if(m.s<0)take("negative",-d);
        if(m.s<=-needed)take("fast_negative",-d);
        if(m.s<0&&abs(m.a+7617)<=800){
           take("aligned",-d);
           if(m.s<=-needed)take("fast_aligned",-d);
        }
        if(m.s<0&&d<50)take("within50",-m.s);
    }
    if(w==1189||w==1190){
       string name=to_string(w)+" ";
       float vx=m.s*sn(m.a),vz=m.s*cs(m.a);
       if(vx<0&&vz>0){
         if(m.s>0)exits.push_back({path,id,k,m,w});
         take(name+(m.s>0?"positive":"negative"),fabs(m.s));
         double gap=hypot(m.x-1889.3011474609375,m.z+5819.1611328125);
         int da=abs(int(s16(m.a-(-14033)-(m.s>0?0:32768))));
         take(name+"exit",-gap);
         if(m.s>0)take(name+"positive_exit",-gap);
         if(da<=800)take(name+"aim",fabs(m.s));
         if(fabs(m.s)>=306)bins[{w,m.a}]++;
       }
    }
    if(m.x>450 && m.x<2180 && m.z>-6410 && m.z<-4340 && m.s<=-310 && m.f!=1177){
        auto key=make_tuple(m.x,m.y,m.z,m.s,m.a);
        if(seen.insert(key).second)ramps.push_back({path,id,k,m,last});
    }
  }
}

// One supplied facing on the actual row 6249 return. Keep its other fields
// and allow more ordinary reflections. The speed guard is evaluated after decay.
void shortcut(){
    assert(cuts.size()==23);
    long trials=0,pairs=0,turns=0,fast=0;
    double closest=1e9;
    string winner;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:trials,pairs,turns,fast)
    for(size_t i=0;i<cuts.size();i++){
        const auto &r=cuts[i];
        for(int a=-32768;a<=32767;a++){
            M m=r.m;
            m.a=a;
            trials++;
            for(int k=r.k+1;fabs(m.s)>=307;k++){
                Events e;
                int w=frame(m,e);
                if(e.pair){
                    pairs++;
                    #pragma omp critical
                    cout<<"shortcut pair "<<r.k<<" "<<a<<" "<<k<<" "<<e.pair<<" "<<m.s<<endl;
                }
                if(w<0)break;
                if(w!=1189&&w!=1190)continue;
                if(m.s<=0||sn(m.a)>=0||cs(m.a)<=0)continue;
                turns++;
                if(m.s<312.692230224609375f)continue;
                fast++;
                double d=hypot(m.x-1889.306640625,m.z+5819.15185546875);
                #pragma omp critical
                if(d<closest){
                    closest=d;
                    ostringstream o;
                    o<<setprecision(10)<<d<<" "<<r.k<<" "<<a<<" "<<k<<" "<<w<<" "<<m.x<<" "<<m.z<<" "<<m.s<<" "<<m.a;
                    winner=o.str();
                }
            }
        }
    }
    cout<<"shortcut "<<trials<<" "<<pairs<<" "<<turns<<" "<<fast<<" "<<winner<<endl;
}
void survey(){
   long trials=0, turns=0, pairs=0, good=0, xs=0;
   #pragma omp parallel for schedule(dynamic,24) reduction(+:trials,turns,pairs,good,xs)
   for(size_t i=0;i<ramps.size();i++){
       auto &r=ramps[i];
       if(r.m.z< -6200||r.m.x<990||r.m.z> -4780)continue;
       xs++;
       for(int a=-9200;a<=-6640;a+=16){
          for(int bit:{0,15}){
             trials++;
             M m=r.m;
             m.a=a+bit;
             M mt{};
             int t=0,wall=0;
             for(int j=1;j<=10&&fabs(m.s)>306;j++){
                Events e;
                int w=frame(m,e);
                if(e.pair&&t){
                    pairs++;
                    if(w==-1&&m.x>=919){
                        good++;
                        #pragma omp critical
                        {
                          cout<<"hit "<<r.path<<" "<<r.id<<" "<<r.k<<" "<<r.last<<" "<<r.m.a<<" "<<a+bit<<" "<<wall<<" "<<t<<" "<<e.pair<<" "<<j<<setprecision(10)<<" "<<r.m.x<<" "<<r.m.z<<" "<<r.m.s<<" "<<mt.x<<" "<<mt.z<<" "<<mt.s<<" "<<mt.a<<" "<<m.x<<" "<<m.z<<" "<<m.s<<endl;
                        }
                    }
                }
                if(w){
                  if(t||!(w==1189||w==1190))break;
                  mt=m;t=j;wall=w;turns++;
                }
             }
          }
       }
   }
   cout<<"summary "<<xs<<" "<<trials<<" "<<turns<<" "<<pairs<<" "<<good<<endl;
}
// Find modest speed adjustments at actual westward turns on 1189 and 1190.
void departures(){
    long trials=0,hits=0;
    #pragma omp parallel for schedule(dynamic,16) reduction(+:trials,hits)
    for(size_t i=0;i<exits.size();i++){
        auto &r=exits[i];
        M src=r.m;
        // Aim at the center of the raw T11 query window for a 13-quarter crossing.
        int a0=angle(-5598.5f-src.z,917.5f-src.x)&~15;
        float length=hypot(917.5f-src.x,-5598.5f-src.z);
        if(a0< -14720 || a0> -11520 || length<960 || length>1070)continue;
        float best=1e6;
        string winner;
        for(int a=a0-48;a<=a0+48;a+=16){
            // Estimate the 4th-update speed that gets to the raw X window,
            // by matching X near 993 before the last quarter, then scan a local grid.
            float v=length/(3.25f*.984f)-1.8f;
            v-=2;
            for(int it=0;it<5;it++){
                M m=src;m.a=a;m.s=v+4;
                bool ok=true;
                for(int h=0;h<3;h++)if(frame(m)){ok=false;break;}
                if(!ok)break;
                float x=m.x;
                if(x>=993&&x<993.01f)break;
                v+=(x-993.002f)/2.9f;
            }
            int mid=roundf(v*2048);
            for(int step=max(306*2048,mid-20);step<=min(330*2048,mid+4);step++){
                M m=src;
                m.a=a;
                m.s=step/2048.f+4;
                trials++;
                if(frame(m)||frame(m)||frame(m))continue;
                if(m.x<993||m.z>-5614||(m.f!=1510&&m.f!=1511))continue;
                Events e;
                if(frame(m,e)!=-1||!e.pair||m.x<919)continue;
                hits++;
                float ds=step/2048.f+4-src.s;
                if(ds>=best)break;
                best=ds;
                float dv=hypot(src.s*sn(src.a)-(m.s+4)*sn(a),src.s*cs(src.a)-(m.s+4)*cs(a));
                ostringstream o;
                o<<setprecision(10)<<"exit "<<ds<<" "<<abs(a-src.a)<<" "<<dv<<" "<<r.path<<" "<<r.id<<" "<<r.k<<" "<<r.last<<" "<<src.x<<" "<<src.z<<" "<<src.s<<" "<<src.a<<" "<<m.s+4<<" "<<a<<" "<<e.pair<<" "<<m.x<<" "<<m.z;
                winner=o.str();
                break;
            }
        }
        if(!winner.empty()){
            #pragma omp critical
            cout<<winner<<"\n";
        }
    }
    cout<<"exits "<<exits.size()<<" "<<trials<<" "<<hits<<endl;
}
// Vary the prepared "first" start near the reverse screen's lower edge.
// This is a local heuristic. Keep Y fixed at the actual end of sample 3697.
void refine(){
    for(int j=0;j<=100;j++){
        float v=308.689971923828125f+j/32768.f;
        for(int shift=0;shift<100;shift++){
            float z=-5382.0830078125f+(shift%2?-1:1)*(shift/2)*.00048828125f;
            M start{1516.1983642578125f,-2272.539794921875f,z,-(v+6),-7617,1509};
            // Retarget X at the corner. 3.86 approximates 1/(wall normal Z)^2.
            for(int round=0;round<2;round++){
                M m=start;
                if(frame(m)||frame(m)!=1189)break;
                frame(m);frame(m);frame(m);
                start.x-=(m.x-993.00006103515625f)*3.86f;
            }
            for(int u=-9;u<=9;u++){
                M m=start;
                m.x+=u*.0001220703125f;
                M original=m;
                if(frame(m)||frame(m)!=1189)continue;
                M ref=m;
                float d=ts[1189].x*m.x+ts[1189].z*m.z+ts[1189].o;
                if(fabs(d-50)>.002||m.f!=1507||m.a!=-14033)continue;
                if(frame(m)||frame(m)||frame(m))continue;
                M corner=m;
                Events e;
                if(frame(m,e)==-1&&e.pair&&m.x>=919){
                    printf("refined %.12f pair %d start ",v,e.pair);
                    original.print();ref.print();corner.print();m.print();puts("");
                    return;
                }
            }
        }
    }
    assert(false);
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
        cout<<"batch "<<file<<" "<<i<<endl;
    }
    // Positive control. The separate JP script uses the same assisted start.
    M m={1515.711181640625f,-2272.539794921875f,-5382.08447265625f,-314.691986083984375f,-7617,0};
    for(int i=1;i<=6;i++){
        Events e;
        int w=frame(m,e);
        if(i==2)assert(w==1189&&m.a==-14033&&m.f==1507);
        else if(i==6)assert(e.pair==1034&&w==-1&&m.x>=919);
        else assert(w==0&&!e.pair);
    }
    refine();
    shortcut();
    survey();
    departures();
    cout<<"ramps "<<ramps.size()<<endl;
    for(auto &[name,s]:stats)cout<<name<<" "<<s.n<<" "<<setprecision(10)<<s.val<<" "<<s.line<<endl;
    for(auto &[key,n]:bins)cout<<"bin "<<key.first<<" "<<key.second<<" "<<n<<endl;
}
