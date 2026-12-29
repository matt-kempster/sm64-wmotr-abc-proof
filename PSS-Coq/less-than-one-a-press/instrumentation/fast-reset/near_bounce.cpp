// Low approach to BBMaths' target. Read the existing static PSS table.
// Grant a launch from *any* point of the recorded supports, one rebound
// on any update, and allow arbitrary steering. No input route is assumed.
#include "../late-1042/search/motion.h"

namespace near_bounce {
// 10Y+Z loses little on the final decline. Replace Z by a monotone
// 1-Lipschitz coordinate constant throughout all possible +Z pushes at
// the low heights of this approach. Every new wall pass is separate.
constexpr int low=-1300, entry=4000, exitZ=4700, farZ=5900;
int project(int z){return clamp(z,low,farZ)-clamp(z-entry,0,exitZ-entry);}
struct Range{float l,h;};
Range sub(Range a,Range b){return {a.l-b.h,a.h-b.l};}
Range mul(Range a,float b){return b>=0?Range{a.l*b,a.h*b}:Range{a.h*b,a.l*b};}
bool mayHit(const Tri&t,Range x,Range z){
    Range y{float(t.low),float(min(-2000,t.high))};
    if(y.l>y.h)return false;
    auto a=mul(x,t.x),b=mul(y,t.y),c=mul(z,t.z);
    if(a.l+b.l+c.l+t.o>50||a.h+b.h+c.h+t.o< -50)return false;
    Range p=t.proj?mul(z,-1):x;
    for(int j=0;j<3;j++){
        Range h{t.h[j],t.h[j]},u{t.u[j],t.u[j]};
        auto d=sub(mul(sub(h,y),t.du[j]),mul(sub(u,p),t.dh[j]));
        if(t.pos?d.l>0:d.h<0)return false;
    }
    return true;
}
void walls(){
    vector<const Tri*> positive;
    for(auto &t:ts)if(t.id&&fabsf(t.y)<=.01f&&t.low<=-2000&&t.z>0)
        positive.push_back(&t);
    // Every triangle sees the original coordinates. Ignore negative
    // pushes. For a possible hit allow both radii, then round outward.
    // Use all positive walls in all cells regardless of partition.
    int top=-9999,lowest=9999,highest=-9999,right=9999,cells=0,bad=0;
    set<int> middle;
    for(int x=-8192;x<8192;x+=64)for(int z=-8192;z<8192;z+=32){
        int gain=0;
        for(auto t:positive)if(mayHit(*t,{float(x),float(x+64)},{float(z),float(z+32)})){
            gain+=int(ceil(100.*t->z+.01));
            if(z>0&&z<5400)middle.insert(t->id);
        }
        if(!gain)continue;
        cells++;
        if(z<0)top=max(top,z+32+gain);
        else if(z<5400){lowest=min(lowest,z);highest=max(highest,z+32+gain);}
        else right=min(right,z);
        if(project(z)!=project(z+32+gain))bad++;
    }
    printf("walls %zu cells %d upper %d entrance [%d,%d] far %d leaking %d ids",positive.size(),cells,top,lowest,highest,right,bad);
    for(int i:middle)printf(" %d",i);
    puts("");
    assert(cells>0&&bad==0);
}

// The rebound quarter's negative displacement is optional here.
// An upward snap of <79 is allowed by the integer floor test. One
// extra unit covers position rounding on a flight of <= 200 updates.
// Count full updates before Z. i=0 means no bounce. Values doubled.
int gain2(int i,int n){
    int y=i?158:0;
    for(int k=0;k<i-1;k++)y+=max(-150,-8*k);
    for(int k=0;k<n;k++)y+=max(-150,min(75,4*i)-8*k);
    return y;
}
struct Best{
    int score2=INT_MIN,i=0,n=0;
    void add(int s,int a,int b){if(s>score2)*this={s,a,b};}
};
Best peak(int weight,int pace,int age,bool bounce=true){
    assert(75*weight>=pace&&age<=30);
    Best b;
    // Past 30 on either side an extra step loses 75 Y and can gain
    // at most pace Z. Rebound velocity has also stopped increasing.
    for(int i=0;i<=(bounce?30:0);i++)for(int n=max(0,age-i);n<=30;n++)
        b.add(weight*gain2(i,n)+2*pace*(i+n),i,n);
    return b;
}

const set<int> finalRoad={777,778,782,1410,1417,1585,1658,1659};
int score(const Tri&t,int weight,bool flat){
    int best=INT_MIN;
    for(auto p:t.v){
        // Ignore the upper clamps at the source. max(z,low) is
        // convex, so its maximum plus weight*y is at a vertex.
        best=max(best,weight*p.y+(flat?max(low,p.z):p.z));
    }
    return best;
}
void report(int top,int weight,bool flat,int age,int pace){
    auto b=peak(weight,pace,age);
    // One unit for the floor query, one for in-flight rounding.
    // Grant up to 34 Z from the support point through the last
    // ground quarter, including truncation but excluding wall pushes.
    int need=2*((flat?project(5653):5653)-4424*weight-top-34-2*weight);
    printf("weight %d transformed %d age %d pace %d max %.1f i%d n%d short %.1f\n",
        weight,flat,age,pace,b.score2*.5,b.i,b.n,(need-b.score2)*.5);
}
// Even grant immediate ground-pound eligibility to a flying kick.
// Non-bouncing flight has vertical velocities w,w-4,... down to -75.
// Check the largest possible launch up through +28. Smaller starting
// velocities only reduce the same flight's height at every time.
void direct(int high,int road){
    for(int w:{0,20,28}){
        int last=0,y=0,top=0,peak=0,at=0;
        for(int n=0;n<=200;n++){
            if(high+y+2>=-4424)last=n;
            peak=max(peak,y);
            if(10*y+120*n>top)top=10*y+120*n,at=n;
            y+=max(-75,w-4*n);
        }
        int early=project(5653)-low-34-120*last;
        int late=project(5653)-4424*10-road-34-20-top;
        printf("direct vy %d peak %d earlier time %d short %d road gain %d t%d short %d\n",
            w,peak,last,early,top,at,late);
        assert(early>0&&late>0&&high+peak+2+150<=-2000);
    }
}
void checkTrace(){
    ifstream f("../near-pound/held.csv");assert(f);
    string line;getline(f,line);
    set<int> first,second;
    int top=INT_MIN,road=INT_MIN,flat=INT_MIN,last=0,count=0;
    float v=0;
    map<int,float> rates;
    struct Sample {int s,id; double y,z,v;};
    vector<Sample> samples;
    int maxY=INT_MIN,firstZ=INT_MIN;
    while(getline(f,line)){
        vector<string> row;istringstream in(line);string token;
        while(getline(in,token,','))row.push_back(token);
        int s=stoi(row.at(0));
        if(s<3730||s>3956||(s!=3730&&row.at(4)!="butt slide"))continue;
        int id=stoi(row.at(10));auto &t=ts[id];assert(t.id&&t.y>0);
        v=max(v,abs(stof(row.at(8))));
        if(stof(row.at(6))>=-4169)last=s;
        count++;
        samples.push_back({s,id,stod(row.at(6)),stod(row.at(7)),abs(stod(row.at(8)))});
        if(finalRoad.count(id)){
            second.insert(id);
            road=max(road,score(t,10,false));
            flat=max(flat,score(t,10,true));
        }else{
            first.insert(id);top=max(top,score(t,2,false));
            rates[id]=max(rates[id],abs(stof(row.at(8))));
            for(auto p:t.v){maxY=max(maxY,p.y);firstZ=max(firstZ,p.z);}
        }
    }
    printf("ground %d max speed %.9g last Y>=-4169 %d earlier %zu road %zu tops %d %d %d\n",
        count,v,last,first.size(),second.size(),top,road,flat);
    assert(first.size()==44&&second.size()==7&&top==-9244&&road==-41752);
    for(int id:finalRoad){
        assert(score(ts[id],10,true)<=flat);
        for(auto p:ts[id].v)assert(p.y<=-4034);
    }
    assert(flat==-41640);
    for(int age:{0,30}){
        report(top,2,false,age,120);
        report(road,10,false,age,120);
        report(flat,10,true,age,120);
    }
    for(int pace:{130,140,150,160,170})report(flat,10,true,30,pace);
    int a=INT_MIN,b=INT_MIN;
    for(int i=0;i<=30;i++)for(int n=0;n<=30;n++){
        a=max(a,gain2(i,n));if(i+n>=30)b=max(b,gain2(i,n));
    }
    printf("vertical max %.1f after 30 %.1f\n",a*.5,b*.5);
    assert(a==166&&b==-510);
    assert(maxY+2+a*.5+150<=-2000&&firstZ<=low);
    direct(maxY,flat);
    int law[201];fill(begin(law),end(law),INT_MIN);
    for(int i=0;i<=200;i++)for(int n=0;i+n<=200;n++)
        law[i+n]=max(law[i+n],gain2(i,n));
    // Use all hits during the first 200 updates, even before the
    // timer could actually clear. After that point terminal gravity
    // has already taken Mario below the goal and still falling.
    assert(law[200]+2*maxY<-4424*2-4);
    double least=1e9;
    int witness=0;
    for(auto [id,speed]:rates){
        int h=INT_MIN;
        for(auto p:ts[id].v)h=max(h,p.y);
        int count=0;
        for(int k=1;k<=200;k++)if(law[k]+2*h+4>=-4424*2)count=k;
        assert(count>0);
        // Grant 11 for first slide; use +2 to cover 10 sideways
        // orthogonal to a forward envelope of magnitude >=40.
        double span=project(5653)-low-34;
        double need=span/count-2-.153*(count+1)*.5;
        double shortfall=(need-max(40.,speed+11.))*count;
        printf("floor %d maxY %d time %d recorded %.6f need %.5f margin %.4f\n",id,h,count,speed,need,shortfall);
        // Reproduce the (file line, mean progress allowance) pairs in
        // NearFinish. The proof uses an upper bound on duration and
        // rounds both the initial speed and the mean pace upward.
        int duration=(2*h+13919)/150;
        int initial=int(ceil(max(40.,speed+11.)));
        int pace=initial+2+(8*(duration+1)+99)/100;
        assert(count<=duration && (2*h+13919)*pace<150*6219);
        printf("Rocq (%d,%d)\n",id,pace);
        if(shortfall<least){least=shortfall;witness=id;}
    }
    assert(least>277&&witness==1446);
    // Separate the measured height from the highest vertex on a
    // triangle. Which sampled departure has the smallest speed gap?
    double missing=1e9;
    int cutoff=0,eligible=0,near=0;
    for(auto a:samples){
        if(a.y> -3834)cutoff=a.s;
        if(a.s>=3822&&a.s<=3897){
            assert(a.y<=-3135&&a.z<=low);
            eligible++;
        }
        int n=0;
        for(int k=30;k<=200;k++)if(law[k]+2*a.y+4>=-4424*2)n=k;
        if(n==0)continue;
        double z=min(double(farZ),max(double(low),a.z))-clamp(a.z-entry,0.,double(exitZ-entry));
        double needed=(project(5653)-z-34)/n-2-.153*(n+1)*.5;
        double gap=needed-max(40.,a.v+11);
        if(gap<missing){missing=gap;near=a.s;}
        if(a.s==3831)printf("sample %d on %d Y %.6f n %d need %.6f short %.6f\n",a.s,a.id,a.y,n,needed,gap);
    }
    printf("live cutoff %d, capped region %d samples, smallest deficit %.6f on %d\n",cutoff,eligible,missing,near);
    assert(cutoff==3878&&eligible==76&&near==3831&&missing>10.88);
    printf("all earlier supports Y <= %d Z <= %d min margin %.4f on %d\n",maxY,firstZ,least,witness);
}
}
int main(){init();near_bounce::checkTrace();near_bounce::walls();}
