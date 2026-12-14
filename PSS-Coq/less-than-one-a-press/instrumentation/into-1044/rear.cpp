// Synthetic, unsteered rear exits. See README for domain and exclusions.
#include "../late-1042/search/motion.h"

int main() {
    init();
    const float goal = 321.97589111328125f;
    for (int n = 51; n <= 60; n++) {
        int completed = 0, final44 = 0, earlier44 = 0, same = 0, predecessor = 0;
        double nearest = 1e30;
        M best{};
        float start = 0;
        for (int k = -15072; k <= -10356; k++) {
            float v = goal + n;
            M m{.5f*k, -4587, 6475-v, -v, 0, 1794};
            bool early = false;
            for (int i = 1; i <= n; i++) {
                int w = frame(m);
                if (w < 0) break;
                if (i == n-3 && (w == 1185 || w == 1186) && m.s > 0) predecessor++;
                if (w == 1044 && m.s < 0 && i < n) early = true;
                if (i != n) continue;
                completed++;
                assert(fabsf(m.s) == goal);
                if (w == 1044 && m.s < 0) {
                    final44++;
                    if (m.a >= -11692 && m.a <= -11684) same++;
                }
                double d = hypot(m.x-1477.9232177734375, m.z+4398.4619140625);
                if (d < nearest) { nearest = d; best = m; start = .5f*k; }
            }
            if (early) earlier44++;
        }
        printf("%d %d completed %d earlier %d predecessor %d final %d yaw. Nearest %.4f at %.1f:",
               n, completed, earlier44, predecessor, final44, same, nearest, start);
        best.print(); puts("");
    }
}
