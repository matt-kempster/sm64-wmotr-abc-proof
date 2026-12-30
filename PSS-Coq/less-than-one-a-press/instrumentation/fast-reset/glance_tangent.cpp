// Conditional geometry only. Can the same direction repeat along 1067?
// Run from corner-study. Directions are intended relative angles in units
// of 16 and magnitudes in units of 1/64. No assumption that every bin has a raw pad preimage.
#include "../late-1042/search/motion.h"

struct Slide {
    float x, y, z, vx, vz;
    int face, heading, floor, last = 0;
    vector<pair<int,float>> inputs = {};

    bool direction(int id, int intended, float mag) {
        auto const& t = ts[id];
        float f = cs(intended);
        if (f < 0) return false; // only using positive forward inputs
        float loss = mag*f*.02f+.98f;
        float old = sqrtf(vx*vx+vz*vz);
        vx += vz*mag*sn(intended)*.05f;
        vz -= vx*mag*sn(intended)*.05f;
        float turned = sqrtf(vx*vx+vz*vz);
        float gravity = 10.f*sqrtf(t.x*t.x+t.z*t.z);
        vx = (vx*old/turned+gravity*sn(t.ang))*loss;
        vz = (vz*old/turned+gravity*cs(t.ang))*loss;
        heading = angle(vz,vx);
        // Restrict to the exact negative-quarter-turn case.
        if (s16(face-heading) != -16384) return false;
        return true;
    }
    bool poll(int intended, float mag) {
        wall(x,y+60,z,50,0);
        wall(x,y+30,z,24,0);
        float h;
        floor = floorAt(x,y,z,h);
        if (floor != 1409 && floor != 1412 && floor != 1420) return false;
        if(!direction(floor,intended,mag)) return false;
        for(int i=1; i<=4; ++i) {
            x += ts[floor].y*(vx*.25f);
            z += ts[floor].y*(vz*.25f);
            wall(x,y+30,z,24,i);
            last = wall(x,y+60,z,50,i);
            if (last && last != 1067 && last != 1066) return false;
            floor = floorAt(x,y,z,h);
            if ((floor != 1409 && floor != 1412 && floor != 1420) || y > h+100 || h > y+78) return false;
            y = h;
        }
        if (!last || abs(int(s16(ts[last].ang-face)))<=21845) return false;
        heading = s16(2*ts[last].ang-heading+32768);
        assert(sqrtf(vx*vx+vz*vz) < 4.f);
        vx = 4.f*sn(heading);
        vz = 4.f*cs(heading);
        return true;
    }
};

int main(int argc, char** argv) {
    init();
    assert(ts[1067].ang == -18872 && ts[1066].ang == -18872);
    const int heading = 30280, face = heading-16384;
    // Keep the position observed on 6699. Supply the other components.
    Slide a{-5873.2177734375f,-3942.06689453125f,-2610.992431640625f,
            4*sn(heading),4*cs(heading),face,heading,1409};
    const auto startState=a;
    printf("Hypothetical velocity %.9g %.9g, heading %d, face %d\n",a.vx,a.vz,heading,face);
    using Key = tuple<float,float,float,int>;
    map<Key,Slide> states;
    states.emplace(Key{a.x,a.y,a.z,a.floor},a);
    array<vector<pair<int,float>>,2048> bins;
    for (int id: {1409,1412,1420}) {
        for(int j=1; j<=64;j++) for(int d=0;d<=16384;d+=16) {
            Slide b=a;
            if(b.direction(id,d,j/64.f)) bins[id].emplace_back(d,j/64.f);
        }
        printf("Floor %d bins %zu\n",id,bins[id].size());
    }
    int prev = 0;
    for(int i=1;i<=300;i++) {
        map<Key,Slide> next;
        int paired=0;
        for(auto const& entry:states) {
            // Keep a small frontier. Produces a path, never an exclusion.
            if(next.size()>=32) break;
            const auto &start=entry.second;
            for(auto [d,m]:bins[start.floor]) {
                Slide b=start;
                if(!b.poll(d,m) || b.heading != heading || b.z >= start.z) continue;
                b.inputs.emplace_back(d,m);
                if(b.floor!=start.floor) ++paired;
                next.emplace(Key{b.x,b.y,b.z,b.floor},b);
            }
        }
        if(next.empty()) {
            printf("Stopped after %d, floor %d at (%.9g, %.9g, %.9g)\n",i-1,a.floor,a.x,a.y,a.z);
            Slide check=startState;
            assert(int(a.inputs.size())==i-1);
            for(auto [d,m]:a.inputs) {
                bool ok=check.poll(d,m);
                assert(ok && check.heading == heading);
                if(argc==2 && string(argv[1])=="--trace")
                    printf("%d,%.8g,%d,%d,%.9g,%.9g,%.9g\n",d,m,check.floor,check.last,check.x,check.y,check.z);
            }
            assert(a.x==check.x && a.y==check.y && a.z==check.z);
            return 0;
        }
        a=next.begin()->second;
        if(paired || prev!=a.last || i%25==0 || i<10)
            printf("%d  %zu states  floor %d  wall %d (%.9g, %.9g, %.9g)\n",i,next.size(),a.floor,a.last,a.x,a.y,a.z);
        prev=a.last;
        states.swap(next);
    }
}
