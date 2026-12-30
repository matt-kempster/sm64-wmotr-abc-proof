// Conditional freefall only. No state is supplied to either controller replay.
#include "rail_quarter.h"

// Carry a single rising update across 770 onto 784. Keep the recorded
// facing and speed. At +16384 relative yaw only the lateral input acts.
// Reject an upper hit, a different lower wall, or a prior touchdown.
// As in quarter(), assume overhead clearance. No lift source is implied.
bool crossing(M m, float lift, Hit &h) {
    assert(0<=lift && lift<=4);
    m.s-=.35f;
    float vx=m.s*sn(m.a)+10.f*sn(m.a+0x4000);
    float vz=m.s*cs(m.a)+10.f*cs(m.a+0x4000);
    for(int q=1;q<=4;++q) {
        m.x+=vx/4;
        m.z+=vz/4;
        m.y+=lift/4.f;
        if(wall(m.x,m.y+150,m.z,50,q)) return false;
        if(wall(m.x,m.y+30,m.z,50,q)!=784) return false;
        float r;
        m.f=floorAt(m.x,m.y,m.z,r);
        if(m.f!=1389 || m.y<=r) return false;
    }
    // The second direction measured from the same +16099 reference
    // facing on the two grounded replays. The camera shifts by 112.
    return quarter(m,-16496,lift-4,h,784,982) && h.climb==982;
}

// For the observed positions, test the first freefall quarter against
// 784. Require a ledge probe AND projected climb endpoint on floor 982.
void test(const vector<string> &field) {
    int n=stoi(field.at(0));
    M m{stof(field[3]),stof(field[4]),stof(field[5]),stof(field[6]),
        stoi(field[7]),stoi(field[2])};
    assert(m.y==ts[m.f].floor(int(m.x),int(m.z)));
    if(n==(field[1]=="stomach slide" ? 6384 : 6379)) {
        for(int lift=0;lift<=4;++lift) {
            Hit h{};
            bool ok=crossing(m,lift,h);
            cerr<<n<<" crossing +"<<lift<<" hit "<<ok;
            if(ok) cerr<<" x "<<h.x<<" z "<<h.z<<" gap "<<h.gap<<" top "<<h.height;
            cerr<<'\n';
        }
        int lo=-1, hi=-1, count=0;
        for(int i=0;i<=4*256;++i) {
            Hit h{};
            if(!crossing(m,i/256.f,h)) continue;
            if(lo<0) lo=i;
            hi=i;
            ++count;
        }
        assert(lo>=0 && count==hi-lo+1);
        cerr<<n<<" lift grid "<<lo/256.f<<" through "<<hi/256.f
            <<" ("<<count<<" hits)\n";
    }
    cout<<field[1]<<','<<n<<','<<m.f;
    for (float vy : {0.f,-1.f,-2.f,-4.f}) {
        int count=0;
        float gap=0;
        for(int da=0;da<65536;da+=16) {
            Hit h{};
            if(!quarter(m,da,vy,h,784,982,1389) || h.climb!=982) continue;
            ++count;
            gap=max(gap,h.gap);
        }
        cout<<','<<count<<','<<gap;
    }
    cout<<'\n';
    if (n==6386 && field[1]=="stomach slide") {
        for (int da : {-16384,-8192,-24576}) {
            Hit h{};
            assert(quarter(m,da,-1,h,784,982,1389) && h.climb==982);
            cerr<<"6386 "<<da<<" corrected "<<h.x<<' '<<h.z
                <<" clearance "<<h.gap<<" rail "<<h.height<<'\n';
        }
    }
}

// Independent backward screen at the two target cells from the trace.
// The velocity is an integer and is applied before ordinary gravity.
// Work in quarters. Grant unrestricted steering and unlimited changes
// of facing within a net uphill displacement budget. This is only the
// vertical and travel test, not a path to the target.
void backward(int x,int z,int a,int b) {
    assert(ts[1389].contains(x,z) && ts[982].contains(a,b));
    float road=ts[1389].floor(x,z), rail=ts[982].floor(a,b);
    cerr<<"Z "<<z<<" road "<<road<<" top "<<rail<<'\n';
    for(int w=0;w<=30;++w) {
        int rise4=0, count=0;
        for(int t=1;t<=128;++t) {
            int vy=max(-75,w-4*((t-1)/4));
            rise4+=vy;
            if(vy>0) continue;
            if(rise4<0) break; // All launches start lower than this target.
            int lo=0,hi=0,hits=0;
            for(int d=1;d<=8*t+2+1778+z;++d) {
                int start=-1778+d;
                assert(ts[1410].contains(-5895,start));
                float y=ts[1410].floor(-5895,start)+rise4/4.f;
                if(y<=road || rail-y<=100) continue;
                if(!hits) lo=d;
                hi=d;
                ++hits;
            }
            if (!hits) continue;
            assert(hits==hi-lo+1);
            if(w==20 || w==25 || w==30 || count==0)
                cerr<<"lift "<<w<<" time "<<t/4.f<<" d "<<lo<<".."<<hi<<'\n';
            count+=hits;
        }
        if (!count) cerr<<"lift "<<w<<" none\n";
    }
}
int main(int argc,char **argv) {
    assert(argc==2);
    init();
    ifstream trace(argv[1]);
    string line;
    getline(trace,line);
    int samples=0;
    cout<<setprecision(10);
    cerr<<setprecision(12);
    cout<<"action,sample,floor,bins0,gap0,bins1,gap1,bins2,gap2,bins4,gap4\n";
    while (getline(trace,line)) {
        stringstream s(line);
        vector<string> field;
        string v;
        while(getline(s,v,',')) field.push_back(v);
        if(stoi(field[0])<6345) continue;
        test(field);
        ++samples;
    }
    assert(samples==114);
    backward(-5894,-1780,-5834,-1779);
    backward(-5893,-1817,-5833,-1816);
}
