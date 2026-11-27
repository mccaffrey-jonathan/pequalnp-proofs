// canon.cpp (audit, independent of the betT code): canonical form of fan-in-2 AND/OR circuits
// under input permutations x topological orders = lex-min over permutations of the greedy
// (smallest-ready-key-first) topological order, key = (a, b, op) with a < b, and = 0 < or = 1.
// Also evaluates each circuit on all 2^n inputs (T_2^n check) and on the weight<=2 points (W1 check).
// usage: canon n mode < file      mode: full | pair (only id and (n-2 n-1)) | none (id only)
// input lines: optional "circuit " prefix, then [["and",[a,b]],...]; output = last gate.
// prints one line per input:  OK|BAD <w1flags> <canonical gate list>
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
struct G { int op, a, b; };
static vector<G> parse(const string &line) {
    vector<G> g; size_t p = 0;
    while ((p = line.find("[\"", p)) != string::npos) {
        G x; x.op = line.compare(p + 2, 2, "or") == 0 ? 1 : 0;
        size_t q = line.find('[', p + 2);
        sscanf(line.c_str() + q, "[%d, %d]", &x.a, &x.b);
        if (x.a > x.b) swap(x.a, x.b);
        g.push_back(x); p = q;
    }
    return g;
}
int main(int argc, char **argv) {
    int n = atoi(argv[1]); string mode = argc > 2 ? argv[2] : "full";
    vector<vector<int>> perms;
    vector<int> pm(n); iota(pm.begin(), pm.end(), 0);
    if (mode == "full") { do perms.push_back(pm); while (next_permutation(pm.begin(), pm.end())); }
    else if (mode == "pair") { perms.push_back(pm); swap(pm[n - 2], pm[n - 1]); perms.push_back(pm); }
    else perms.push_back(pm);
    string line;
    while (getline(cin, line)) {
        if (line.find("[\"") == string::npos) continue;
        vector<G> g = parse(line);
        int s = g.size();
        // full truth table check
        bool ok = true;
        for (int x = 0; x < (1 << n) && ok; x++) {
            vector<int> w(n + s);
            for (int j = 0; j < n; j++) w[j] = x >> j & 1;
            for (int i = 0; i < s; i++) {
                if (g[i].a >= n + i || g[i].b >= n + i || g[i].a == g[i].b) { ok = false; break; }
                w[n + i] = g[i].op ? (w[g[i].a] | w[g[i].b]) : (w[g[i].a] & w[g[i].b]);
            }
            if (ok && w[n + s - 1] != (__builtin_popcount(x) >= 2)) ok = false;
        }
        // W1 on the weight<=2 points: distinct nonzero vectors, every non-output wire read
        vector<u64> v(n + s);
        vector<pair<int,int>> pts;
        for (int j = 0; j < n; j++) pts.push_back({j, -1});
        for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) pts.push_back({a, b});
        for (int j = 0; j < n; j++) { u64 m = 0; for (size_t k = 0; k < pts.size(); k++) if (pts[k].first == j || pts[k].second == j) m |= 1ULL << k; v[j] = m; }
        for (int i = 0; i < s; i++) v[n + i] = g[i].op ? (v[g[i].a] | v[g[i].b]) : (v[g[i].a] & v[g[i].b]);
        bool distinct = true, nonzero = true, allread = true;
        for (int i = 0; i < n + s; i++) { if (v[i] == 0) nonzero = false; for (int j = 0; j < i; j++) if (v[i] == v[j]) distinct = false; }
        vector<int> rd(n + s, 0);
        for (int i = 0; i < s; i++) { rd[g[i].a]++; rd[g[i].b]++; }
        for (int i = 0; i < n + s - 1; i++) if (!rd[i]) allread = false;
        // canonical form
        vector<array<int,3>> best;
        for (auto &P : perms) {
            vector<int> pos(s, -1);  // gate i -> new position
            vector<array<int,3>> seq;
            vector<char> placed(s, 0);
            for (int step = 0; step < s; step++) {
                array<int,3> bk = {INT_MAX, 0, 0}; int bi = -1;
                for (int i = 0; i < s; i++) {
                    if (placed[i]) continue;
                    auto m = [&](int x) { return x < n ? P[x] : (pos[x - n] < 0 ? -1 : n + pos[x - n]); };
                    int ma = m(g[i].a), mb = m(g[i].b);
                    if (ma < 0 || mb < 0) continue;
                    if (ma > mb) swap(ma, mb);
                    array<int,3> k = {ma, mb, g[i].op};
                    if (k < bk) { bk = k; bi = i; }
                }
                placed[bi] = 1; pos[bi] = step; seq.push_back(bk);
            }
            if (best.empty() || seq < best) best = seq;
        }
        printf("%s d%d z%d r%d [", ok ? "OK" : "BAD", distinct, nonzero, allread);
        for (int i = 0; i < s; i++) printf("%s[\"%s\", [%d, %d]]", i ? ", " : "", best[i][2] ? "or" : "and", best[i][0], best[i][1]);
        printf("]\n");
    }
}
