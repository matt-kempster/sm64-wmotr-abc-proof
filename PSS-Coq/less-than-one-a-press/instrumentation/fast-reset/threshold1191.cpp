// One prepared JP step. Start from the via1201 controller state after
// sample 3698 and vary the positive pre-deceleration speed alone.
#include "../late-1042/search/motion.h"

static float speed_at(int word) {
    float v;
    static_assert(sizeof v == sizeof word && numeric_limits<float>::is_iec559);
    memcpy(&v, &word, sizeof v);
    return v;
}

struct Watch {
    int quarter = 0;
    void step(int q, float, float, float, int, float, float) { quarter = q; }
    void touch(int, float, int, float, float, float) {}
};

int main() {
    init();
    // At or below 1 the deceleration action may end. The model here
    // assumes a positive magnitude remains after subtracting one.
    constexpr int first = 1065353217, last = 1140981760;
    assert(speed_at(first) == nextafterf(1.f, 2.f) && speed_at(last) == 520.f);
    vector<unsigned char> outcome(last-first+1);
    int unsupported = 0;
    #pragma omp parallel for schedule(dynamic,8192) reduction(+:unsupported)
    for (int w = first; w <= last; ++w) {
        M m{1575.1424560546875f, -2287.62353515625f, -6266.39892578125f,
            speed_at(w), 19402, 1502};
        Watch watch;
        int result = frame(m, watch);
        if (result == -2 || result == -3 || (result == -1 && m.f != 1653)) ++unsupported;
        if (result == -1) outcome[w-first] = watch.quarter;
    }
    cout << "tested " << outcome.size() << " unsupported " << unsupported << "\n";
    assert(unsupported == 0);

    // Keep every change, including one-word bands. A binary search would
    // silently skip the isolated third-quarter drop.
    vector<pair<int,int>> starts;
    for (int w = first; w <= last; ++w) {
        int q = outcome[w-first];
        if (w == first || q != outcome[w-first-1]) {
            starts.emplace_back(w, q);
            cout << w << " " << setprecision(17) << speed_at(w) << " quarter " << q << "\n";
        }
    }
    const vector<pair<int,int>> expected{
        {1065353217,0}, {1133182493,2}, {1135166579,0}, {1137768105,3},
        {1137768106,0}, {1137768133,3}, {1138649213,2}, {1139015269,1}
    };
    assert(starts == expected);
}
