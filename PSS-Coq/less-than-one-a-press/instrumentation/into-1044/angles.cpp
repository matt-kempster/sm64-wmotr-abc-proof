// Finite heading and speed tests from the three controller departures.
// The common motion filter is a static approximation. Replay any hit.
#include "../late-1042/search/motion.h"

struct Pair {
    int seen = 0;
    bool paired = false;
    void step(int, float, float, float, int, float, float) { seen = 0; }
    void touch(int q, float r, int id, float, float, float) {
        if (q && r == 50 && id == 1034 && seen == q) paired = true;
        seen = q && r == 50 && id == 903 ? q : 0;
    }
};

struct Counts {
    int chain = 0, pair = 0, full = 0;
    float first = 1000;
    void test(M m, int a) {
        m.a = a;
        int target[] = {1186,1041,1189};
        int turns = 0;
        bool ordered = true;
        float v = -m.s;
        for (int i = 1; i <= 24; i++) {
            Pair obs;
            int w = frame(m, obs);
            if (obs.paired) {
                pair++;
                if (turns == 3 && ordered) full++;
                if (first > v) {
                    first = v;
                    printf("first at %.10g yaw %d after %d steps, turns %d, ordered %d, launch",
                           v, a, i, turns, int(ordered));
                    m.print(); puts("");
                }
                return;
            }
            if (w < 0) return;
            if (w) {
                ordered = ordered && turns < 3 && target[turns] == w;
                if (++turns == 3 && ordered) chain++;
            }
        }
    }
    void print() { printf("chain %d, pair %d, pair directly after sequence %d\n", chain, pair, full); }
};

int main() {
    init();
    M pos[] = {
        {1477.9232177734375f,-2147.73779296875f,-4398.4619140625f,-278.0166015625f,0,1518},
        {1477.92333984375f,-2147.73779296875f,-4398.4619140625f,-284.6192626953125f,0,1518},
        {1473.7978515625f,-2157.46435546875f,-4470.498046875f,-290.88385009765625f,0,1518},
    };
    for (M m : pos) {
        Counts h;
        for (int a = -32768; a < 32768; ++a) h.test(m,a);
        h.print();
    }
    M m = pos[0];
    m.s = -321.97589111328125f;
    Counts check;
    for (int a = -32768; a < 32768; ++a) check.test(m,a);
    check.print();
    assert(check.full >= 9);

    // Vary speed on the exact XYZ using steps of 1/8 and each yaw in a
    // sector around the target. Include the verified value as a control.
    Counts grid;
    for (int k = 352; k >= 0; --k) {
        m.s = -321.97589111328125f + k/8.f;
        for (int a = -14144; a < -9216; ++a) grid.test(m,a);
    }
    grid.print();

    // Every binary32 magnitude from 321.5 to 322, in a narrow sector.

    map<int, vector<int>> runs;
    for (int k = 0; k <= 16384; k++) {
        m.s = -321.5f - k/32768.f;
        for (int a = -11712; a < -11664; a++) {
            M state = m;
            state.a = a;
            for (int j = 1; j <= 13; ++j) {
                Pair obs;
                int w = frame(state, obs);
                int next = j==3 ? 1186 : j==6 ? 1041 : j==9 ? 1189 : 0;
                if (j == 13) {
                    if (obs.paired && w == -1) runs[a].push_back(k);
                } else if (w != next) { break; }
            }
        }
    }
    for (auto &[a,ks] : runs) {
        printf("yaw %d count %zu min %.12f max %.12f\n",
               a,ks.size(),321.5+ks.front()/32768.,321.5+ks.back()/32768.);
    }
}
