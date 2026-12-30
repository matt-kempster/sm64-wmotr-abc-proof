// Does a freefall quarter fit if a different action supplies it?
// Keep the observed X,Z, facing and forward speed. First use the recorded
// Y, then scan a vertical slice. Freefall is a mathematical premise.
#include "../late-1042/search/motion.h"

struct Hit {
    int dyaw;
    float vx, vz, x, z, gap, height;
    int climb;
};

// The observed speeds keep the air update inside both drag thresholds.
// Enumerate the full-magnitude intended directions, one per trig bin.
// The game looks up the sine and cosine after dropping four low bits.
bool quarter(M m, int da, float vy, Hit &out, int face=783, int rail=981) {
    assert(m.s > 0.35f && m.s < 4.f);
    float speed = (m.s - .35f) + cs(da)*1.5f;
    float side = sn(da)*10.f;
    float vx = speed*sn(m.a) + side*sn(m.a+0x4000);
    float vz = speed*cs(m.a) + side*cs(m.a+0x4000);
    float ix = m.x+vx/4, iz = m.z+vz/4, y = m.y+vy/4;
    float x=ix,z=iz,r,h;
    int upper=wall(x,y+150,z,50,1), lower=wall(x,y+30,z,50,1);
    if (upper || lower!=face || (x-ix)*vx+(z-iz)*vz>0) return false;
    if (floorAt(x,y,z,r)!=m.f || y<=r) return false;
    float a=x-ts[face].x*60.f,b=z-ts[face].z*60.f;
    if (floorAt(a,y+160,b,h)!=rail || h-y<=100) return false;
    // If a climb finishes at the grab position, its final translation
    // is 14 units inward. Only check the floor under that endpoint.
    int yaw=ts[face].ang+0x8000;
    float atEnd;
    int climb=floorAt(a+14.f*sn(yaw),h,b+14.f*cs(yaw),atEnd);
    out={int(s16(da)),vx,vz,x,z,y-r,h,climb};
    return true;
}

// One geometric probe per unit of Z, independent of both replays.
// Approach horizontally from the road into the wall, with feet one
// unit above it. Check the ledge query and final climb translation.
void segment() {
    using Key=tuple<int,int,int,int>;
    map<Key,vector<int>> cells;
    for(int n=-1778;n>=-2609;--n) {
        float iz=n-.5f;
        float ix=(49.5f-ts[783].z*iz-ts[783].o)/ts[783].x;
        float x=ix,z=iz,r,h;
        int f=floorAt(ix,-4034.f-.112f*(iz+1778.f),iz,r);
        if(!f) continue;
        float y=r+1.f;
        int upper=wall(x,y+150,z,50,1), lower=wall(x,y+30,z,50,1);
        if(upper || (lower!=783 && lower!=784) || x>ix) continue;
        int road=floorAt(x,y,z,r);
        if(!road || y<=r) continue;
        float a=x-ts[lower].x*60.f, b=z-ts[lower].z*60.f;
        int rail=floorAt(a,y+160,b,h);
        if(!rail || h-y<=100) continue;
        int yaw=ts[lower].ang+0x8000;
        float end;
        int last=floorAt(a+14.f*sn(yaw),h,b+14.f*cs(yaw),end);
        cells[{lower,road,rail,last}].push_back(n);
    }
    for(const auto &[key,ns]:cells) {
        auto [lower,road,rail,last]=key;
        cerr<<"wall "<<lower<<", road "<<road<<", grab "<<rail
            <<", endpoint "<<last<<", cells "<<ns.size()
            <<", Z indices "<<ns.front()<<" to "<<ns.back()<<"\n";
    }
}

int main(int argc,char **argv) {
    assert(argc==2);
    init();
    segment();
    ifstream trace(argv[1]);
    string line;
    getline(trace,line);
    int samples=0;
    cout<<setprecision(9);
    cout<<"sample,vy,bins,exampleDeltaYaw,vx,vz,pushedX,pushedZ,clearance,railY,end981,end982,end983,endOther\n";
    while (getline(trace,line)) {
        stringstream s(line);
        vector<string> field;
        string v;
        while(getline(s,v,',')) field.push_back(v);
        int n=stoi(field.at(0));
        bool belly=field.at(1)=="stomach slide";
        int end=belly ? 6703 : 6698;
        if(n==6400 && belly) {
            M early{stof(field[3]),stof(field[4]),stof(field[5]),stof(field[6]),stoi(field[7]),1389};
            assert(early.y==ts[1389].floor(int(early.x),int(early.z)));
            // Stick (70,0) on the following update. Only the direction
            // and initial state come from the replay, not the air action.
            for(float vy:{0.f,-.5f,-1.f,-2.f,-4.f}) {
                Hit h;
                if(quarter(early,-16384,vy,h,784,982))
                    cerr<<setprecision(9)<<"6400 vy "<<vy<<" x "<<h.x<<" z "<<h.z
                        <<" gap "<<h.gap<<" top "<<h.height<<" endpoint "<<h.climb<<"\n";
            }
        }
        if(n<end-3 || n>end || field.at(2)!="1409") continue;
        M m{stof(field[3]),stof(field[4]),stof(field[5]),stof(field[6]),stoi(field[7]),1409};
        assert(m.y==ts[1409].floor(int(m.x),int(m.z)));
        ++samples;
        for (float vy:{0.f,-.25f,-.5f,-1.f,-2.f,-4.f}) {
            int hits=0, f981=0, f982=0, f983=0;
            Hit best{};
            for(int a=0;a<65536;a+=16) {
                Hit h;
                if(!quarter(m,a,vy,h)) continue;
                ++hits;
                f981+=h.climb==981;
                f982+=h.climb==982;
                f983+=h.climb==983;
                if(h.gap>best.gap) best=h;
            }
            cout<<n<<','<<vy<<','<<hits;
            if(hits) cout<<','<<best.dyaw<<','<<best.vx<<','<<best.vz<<','
                         <<best.x<<','<<best.z<<','<<best.gap<<','<<best.height;
            else cout<<",,,,,,,";
            cout<<','<<f981<<','<<f982<<','<<f983<<','<<(hits-f981-f982-f983)<<'\n';
        }
        // Vertical slice for the actual (84,-33) direction on the belly
        // approach. Offsets are multiples of 1/256 from the recorded road.
        if(n==6703 && belly) {
            for(float vy:{-4.f,-8.f,-12.f,-16.f}) {
                int lo=-1,hi=-1,count=0;
                for(int k=0;k<=8*256;++k) {
                    M lifted=m;
                    lifted.y+=k/256.f;
                    Hit h;
                    if(!quarter(lifted,-25616,vy,h)) continue;
                    if(lo==-1) lo=k;
                    hi=k;
                    ++count;
                }
                assert(lo>=0 && count==hi-lo+1);
                cerr<<setprecision(9)<<"vy "<<vy<<", initial clearance "
                    <<lo/256.f<<" .. "<<hi/256.f<<", grid hits "<<count<<"\n";
            }
        }
    }
    assert(samples==8);
}
