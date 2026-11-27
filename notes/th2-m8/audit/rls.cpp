// rls.cpp (audit): randomized local search for monotone fan-in-2 AND/OR circuits with s gates
// computing T_2^n, output = last gate.  Independent of the betT code.  Fitness = number of
// weight<=2 points where the output is wrong (monotone => correct everywhere when 0).
// Simulated annealing on single-gate mutations; every zero-fitness circuit is printed (deduped
// as gate lists), then the walk continues with neutral moves to diversify.
// usage: rls n s seconds seed maxout
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int n, s; u64 IN[16], TGT, MASK;
struct G { int op, a, b; };
static inline int fit(const vector<G> &g, vector<u64> &w) {
    for (int i = 0; i < s; i++) { u64 x = w[g[i].a], y = w[g[i].b]; w[n + i] = g[i].op ? (x | y) : (x & y); }
    return __builtin_popcountll((w[n + s - 1] ^ TGT) & MASK);
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); s = atoi(argv[2]); double secs = atof(argv[3]); unsigned seed = atoi(argv[4]); long maxout = atol(argv[5]);
    vector<pair<int,int>> pts; for (int j = 0; j < n; j++) pts.push_back({j, -1});
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) pts.push_back({a, b});
    MASK = (pts.size() == 64) ? ~0ULL : ((1ULL << pts.size()) - 1);
    for (int j = 0; j < n; j++) { u64 m = 0; for (size_t k = 0; k < pts.size(); k++) if (pts[k].first == j || pts[k].second == j) m |= 1ULL << k; IN[j] = m; }
    TGT = 0; for (size_t k = n; k < pts.size(); k++) TGT |= 1ULL << k;
    mt19937_64 rng(seed);
    auto rnd = [&](int m) { return (int)(rng() % m); };
    auto randGate = [&](int i, G &g) { int W = n + i; int a = rnd(W), b = rnd(W - 1); if (b >= a) b++; if (a > b) swap(a, b); g = {rnd(2), a, b}; };
    vector<G> g(s); vector<u64> w(n + s); for (int j = 0; j < n; j++) w[j] = IN[j];
    for (int i = 0; i < s; i++) randGate(i, g[i]);
    int f = fit(g, w);
    set<string> seen; long outc = 0; long long it = 0;
    auto t0 = chrono::steady_clock::now();
    double T = 2.0;
    while (true) {
        if ((it & 0xffff) == 0) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (el > secs || outc >= maxout) break;
        }
        it++;
        int i = rnd(s); G old = g[i];
        int kind = rnd(3);
        if (kind == 0) g[i].op ^= 1;
        else { randGate(i, g[i]); if (rnd(2)) g[i].op = old.op; }
        int f2 = fit(g, w);
        T = max(0.05, T * 0.999999);
        if (f2 <= f || exp((f - f2) / T) > (rng() % 1000000) / 1e6) {
            f = f2;
            if (f == 0) {
                string str = "[";
                for (int k = 0; k < s; k++) { char b[64]; snprintf(b, sizeof b, "%s[\"%s\", [%d, %d]]", k ? ", " : "", g[k].op ? "or" : "and", g[k].a, g[k].b); str += b; }
                str += "]";
                if (seen.insert(str).second) { puts(str.c_str()); outc++; }
                if (rnd(1000) == 0) { for (int k = 0; k < s; k++) randGate(k, g[k]); f = fit(g, w); T = 2.0; }
            }
        } else { g[i] = old; }
    }
    fprintf(stderr, "rls n=%d s=%d iters=%lld solutions=%ld\n", n, s, it, outc);
}
