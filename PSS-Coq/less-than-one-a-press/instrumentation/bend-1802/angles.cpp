// Static diagnostic at actual positions two moves before 1044.
// Both signs are intentional. No value here is a global speed threshold.
#include "../late-1042/search/motion.h"
struct Contact {
    bool outer=false, pair=false;
    void step(int,float,float,float,int,float,float) { outer=false; }
    void touch(int q,float r,int w,float,float,float) {
        if(q && r==50 && outer && w==1034) pair=true;
        outer=q && r==50 && w==903;
    }
};
constexpr float T=324.2113037109375f, X=1802, Z=-4154.47509765625f;

struct Scan {
    int turns=0,pairs=0,air=0,full=0;
    void test(M m) {
        int walls[]={1044,1186,1041,1189};
        int k=0;
        bool order=true;
        for(int j=1;j<=24;++j) {
            Contact c;
            int w=frame(m,c);
            if(c.pair) {
                pairs++;
                if(w==-1) {
                    air++;
                    if(order && k==4) full++;
                }
                break;
            }
            if(w<0) break;
            if(w) {
                order = order && k<4 && (w==walls[k] || (k==0 && w==1049));
                if(++k==4 && order) turns++;
            }
        }
    }
};
bool line(M m) {
    for(int j=1;j<=15;j++) {
        Contact c;
        int w=frame(m,c);
        if(j==15) return w==-1 && c.pair;
        if(j==2) {
            if(w!=1044 && w!=1049) return false;
        } else if(w!=(j==5 ? 1186 : j==8 ? 1041 : j==11 ? 1189 : 0)) return false;
    }
    return false;
}
void deck_scan() {
    int deck=0,turns=0,joins=0,t11=0,success=0;
    int minK=0,maxK=-100000000,lo=0,hi=-100000000;
    set<float> targets;
    cout<<setprecision(12);
    // The entire triangle has Z between -4710 and -4029. Allow one
    // extra unit for the truncation to integer coordinates in floorAt.
    for (int k=-4711*4096;k<=-4028*4096;k++) {
        float z=k/4096.f,h;
        if(double(z)!=k/4096. || floorAt(X,-2114,z,h)!=1518) continue;
        deck++;
        M a{X,h,z,T,-19922,1518},m=a;
        if(frame(m)!=0) continue;
        int w=frame(m);
        if((w!=1044 && w!=1049) || m.a!=-11646) continue;
        turns++;
        if(frame(m)!=0 || frame(m)!=0) continue;
        bool exact=m.x==2050.531982421875f && m.y==-2175.08544921875f
                && m.z>=-4663.54296875f && m.z<=-4663.10888671875f
                && m.s==4-T && m.a==-11646;
        joins+=exact;
        if(!line(a)) continue;
        t11++;
        lo=min(lo,k); hi=max(hi,k);
        if(!exact) continue;
        success++;
        targets.insert(m.z);
        minK=min(minK,k); maxK=max(maxK,k);
    }
    cout<<deck<<" on deck, "<<turns<<" on 1044, "<<joins<<" exact, "<<t11<<" paired, "
        <<success<<" both, "<<targets.size()<<" distinct targets"<<endl;
    cout<<lo/4096.f<<" to "<<hi/4096.f<<", span "<<(hi-lo)/2+1<<" values, paired"<<endl;
    cout<<minK/4096.f<<" to "<<maxK/4096.f<<", span "<<(maxK-minK)/2+1<<" values, exact"<<endl;
}

int main() {
    init();
    deck_scan();
    cout<<setprecision(12);
    string label;
    M m;
    while(cin>>label>>m.x>>m.y>>m.z>>m.s>>m.a>>m.f) {
        cout<<label<<" at "<<m.s<<endl;
        Scan s;
        for(int a=-32768;a<32768;a++) {
            m.a=a;
            s.test(m);
        }
        cout<<"turns "<<s.turns<<" pairs "<<s.pairs<<" air "<<s.air<<" ordered "<<s.full<<endl;
        if(label!="tight") continue;
        int lo=roundf(fabsf(m.s)*32768),hi=roundf(325*32768.f);
        for(int sign:{1,-1}) {
            m.a=sign==1?-19922:12846;
            int on=0,ok=0;
            for(int n=lo;n<=hi+1;n++) {
                m.s=sign*n/32768.f;
                bool pass=n<=hi && line(m);
                if(pass && !on) on=n;
                if(!pass && on) {
                    cout<<sign<<" speed band "<<on<<".."<<n-1<<' '<<on/32768.f<<' '<<(n-1)/32768.f<<endl;
                    ok+=n-on;
                    on=0;
                }
            }
            cout<<ok<<" / "<<hi-lo+1<<" speeds"<<endl;
        }
    }
}
