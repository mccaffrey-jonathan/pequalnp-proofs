// Canonical forms of gate-value sets under input permutations.
// usage: vscanon n < solution file (lines "circuit [...]")  -> prints canonical value sets, one per line
// (value = vector on the weight-1/2 points, bit j = e_j then pairs a<b in lex order)
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
int main(int argc, char **argv) {
    int n = atoi(argv[1]);
    int pi[16][16]; int k = n;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) pi[a][b] = pi[b][a] = k++;
    int NB = k;
    vector<u64> inp(n);
    for (int j = 0; j < n; j++) { u64 m = 1ULL << j; for (int b = 0; b < n; b++) if (b != j) m |= 1ULL << pi[j][b]; inp[j] = m; }
    vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
    vector<vector<int>> bitmaps;  // for each permutation: new position of each bit
    do {
        vector<int> bm(NB);
        for (int j = 0; j < n; j++) bm[j] = perm[j];
        for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) bm[pi[a][b]] = pi[perm[a]][perm[b]];
        bitmaps.push_back(bm);
    } while (next_permutation(perm.begin(), perm.end()));
    string line;
    set<vector<u64>> out;
    long long cnt = 0;
    while (getline(cin, line)) {
        if (line.rfind("circuit ", 0) != 0) continue;
        cnt++;
        // parse [["and", [a, b]], ...]
        vector<u64> w(inp.begin(), inp.end());
        size_t p = 0;
        while ((p = line.find("[\"", p)) != string::npos) {
            bool isAnd = line.compare(p + 2, 3, "and") == 0;
            size_t q = line.find('[', p + 2);
            int a, b;
            sscanf(line.c_str() + q, "[%d, %d]", &a, &b);
            w.push_back(isAnd ? (w[a] & w[b]) : (w[a] | w[b]));
            p = q;
        }
        vector<u64> vs(w.begin() + n, w.end());
        vector<u64> best;
        for (auto &bm : bitmaps) {
            vector<u64> t;
            for (u64 v : vs) { u64 r = 0; for (int i = 0; i < NB; i++) if (v >> i & 1) r |= 1ULL << bm[i]; t.push_back(r); }
            sort(t.begin(), t.end());
            if (best.empty() || t < best) best = t;
        }
        out.insert(best);
    }
    fprintf(stderr, "%lld circuits, %zu canonical value sets\n", cnt, out.size());
    for (auto &v : out) { for (size_t i = 0; i < v.size(); i++) printf("%s%llx", i ? " " : "", (unsigned long long)v[i]); printf("\n"); }
}
