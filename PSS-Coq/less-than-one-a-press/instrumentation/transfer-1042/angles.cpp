// Diagnostic only. Keep the recorded position and speed after 1042.
// Give the next update every possible facing, including unreached ones.
#include "../late-1042/search/air.h"

int main() {
    init();
    map<string,int> counts;
    int pairs = 0;
    for (int yaw = -32768; yaw < 32768; ++yaw) {
        M m{1257.89392f, -2302.15454f, -5376.12402f, -294.39212f, yaw, 1515};
        string path;
        bool recorded = false;
        for (int j = 1; j <= 12; ++j) {
            Hist h;
            int w = frame(m,h);
            if (h.pair) ++pairs;
            if (w < 0) break;
            if (w && !recorded) {
                path += "-" + to_string(w);
                if (w == 1189 || w == 1190) {
                    recorded = true;
                    if (j <= 8) {
                        ++counts[path];
                        if (counts[path] == 1) {
                            cout << path << " first at yaw " << yaw << " update " << j;
                            m.print();
                            cout << endl;
                        }
                    }
                }
            }
        }
    }
    for (auto &[s,n]: counts) cout << s << " " << n << endl;
    cout << "Paired queries: " << pairs << endl;
}
