// Static collision calculations for the western bend. No controller state
// is supplied to the game. Use -ffp-contract=off for the wall determinants.
#include "../late-1042/search/motion.h"

static bool insideRoad(int x,int z) {
    return -2797<=z && z<=-1778 && x<=-5822 &&
           28*(-1778-z)<=1019*(x+6869) && 832*(x+5845)<=23*(-1778-z);
}
static double edge(double z) {
    return -6869.+28.*max(0.,-1778.-z)/1019.;
}

static void road() {
    map<int,int> west, others, adjacent;
    int count=0, shared=0, rawRail=0;
    float error=0, peak=-8192;
    int peakX=0,peakZ=0;
    for(int z=-1778;z>=-2797;--z) {
        int first=0;
        for(int x=-6869;x<=-5822;++x) {
            if(!insideRoad(x,z)) continue;
            ++count;
            // Find the nominal road without accepting a higher rail.
            // Use the midpoint of the certified band as the query height.
            float y=(-4281.f-(12*x+130*z+62230)/1000.f);
            float h;
            int f=floorAt(x,y,z,h);
            assert(f>=1389 && f<=1420);
            assert(ts[f].y<.9998477f);
            double b=1000.*h+12*x+130*z+62230;
            assert(-4291800<=b && b<=-4270100);
            int hits=0;
            for(auto t:grid[box(x,z)].f) if(t->contains(x,z)) {
                if(t->id>=1389 && t->id<=1420) {
                    error=max(error,fabsf(h-t->floor(x,z)));
                    ++hits;
                }
                if((981<=t->id && t->id<=984) || (1131<=t->id && t->id<=1133))
                    ++rawRail;
            }
            shared+=hits>1;
            if(x<-5940) {
                ++west[f];
                if(h>peak) { peak=h; peakX=x; peakZ=z; }
            } else ++others[f];
            if(!first) {
                first=x;
                float next;
                ++adjacent[floorAt(x-1,h,z,next)];
            }
        }
        assert(first==int(ceil(edge(z))));
    }
    cout<<"all "<<count<<", shared road "<<shared<<", max variation "<<error
        <<", rail overlaps "<<rawRail<<"\n";
    int total=0;
    for(auto [id,n]:west) {total+=n; cout<<"west "<<id<<" "<<n<<"\n";}
    cout<<"total west "<<total<<", highest "<<peakX<<" "<<peak<<" "<<peakZ<<"\n";
    for(auto [id,n]:adjacent) cout<<"one cell west "<<id<<" "<<n<<"\n";
}

struct Contacts {
    int count=0, next=0, other=0;
    void touch(int,float,int id,float,float,float) {
        if (id==1128 || id==1129) { ++next; other=id; }
        else assert(id==772 || id==779 || id==785 || id==1130);
        ++count;
    }
};

// For each old integer row near the wall compute the road height
// 50 units in from the edge. Both wall halves project along X.
// Sweep every binary32 Z up to two cells either side of that row.
// Also check the radius and corrected position for two chosen X offsets.
static void seam() {
    long long checks=0, pairs=0, cross=0, lowerPairs=0, extra=0;
    double minMargin=1e9;
    float special=0;
    for(int old=-2797;old<=-1776;++old) {
        int ox=int(edge(old)+50.);
        float feet;
        int floor=floorAt(ox,-4034.f-.14f*(old+1778),old,feet);
        assert(floor==1406 || floor==1408 || floor==1416 || floor==1417);
        for(float z=max(-2797,old-2); z<=min(-1776,old+2); z=nextafterf(z,0.f)) {
            ++checks;
            int mask[2]={};
            for(int id:{772,779,785,1130}) {
                auto &t=ts[id];
                assert(t.proj && t.pos && t.x>.999 && t.z>=0);
                for(int j=0;j<2;++j) {
                    float y=feet+(j?60:30);
                    if(y>=t.low && y<=t.high && t.inside(0,y,z))
                        mask[j]|=1<<(id==772?0:id==779?1:id==785?2:3);
                }
            }
            assert(mask[0] && mask[1]);
            if(mask[1]==12) {
                if(!pairs) special=z;
                ++pairs;
            }
            cross+=mask[1]==5;
            lowerPairs+=__builtin_popcount(mask[0])>1;
            for(double d:{47.,49.5}) {
                float x=float(edge(z)+d),w=z;
                Contacts hit;
                assert(!wall(x,feet+30,w,24,1,hit));
                assert(wall(x,feet+60,w,50,1,hit));
                assert(hit.count-hit.next==__builtin_popcount(mask[1]));
                if(hit.next) {
                    assert(z==-2797 && hit.next==1);
                    cout<<"extra wall "<<hit.other<<" old Z "<<old<<" "<<z<<" d "<<d
                                      <<" corrected "<<x<<" "<<w<<" margin "<<x-edge(w)<<"\n";
                    ++extra;
                }
                minMargin=min(minMargin,x-edge(w));
                assert(x-edge(w)>49.98);
                assert(1019*(int(x)+6869)>=28*(-1778-int(w)));
            }
        }
    }
    cout<<"row/Z pairs per height "<<checks<<", upper 772+785 "<<cross
        <<", upper 785+1130 "<<pairs<<", first Z "<<special
        <<", lower doubles "<<lowerPairs<<", next-wall hits "<<extra<<", least final margin "<<minMargin<<"\n";
}

// Each log row is one observed positive contact. Recompute the
// radius-50 correction at that exact query, with no outgoing data
// used until comparison. Does not predict the input to the query.
static void replay(const char *path) {
    ifstream f(path);
    string line;
    getline(f,line);
    map<pair<string,int>,int> matches;
    int count=0;
    while(getline(f,line)) {
        stringstream in(line);
        vector<string> cols;
        string v;
        while(getline(in,v,',')) cols.push_back(v);
        int id=stoi(cols.at(3));
        float x=stof(cols.at(4)), y=stof(cols.at(5)), z=stof(cols.at(6));
        Contacts c;
        assert(wall(x,y,z,50,1,c)==id && c.count==1);
        assert(x==stof(cols.at(7)) && z==stof(cols.at(8)));
        ++matches[{cols[0],id}];
        ++count;
    }
    assert(count==186);
    for(const auto &[key,n]:matches)
        cout<<key.first<<" wall "<<key.second<<" exact "<<n<<"\n";
}

int main(int argc,char **argv) {
    assert(argc==2);
    init();
    cout<<setprecision(13);
    replay(argv[1]);
    road();
    seam();
}
