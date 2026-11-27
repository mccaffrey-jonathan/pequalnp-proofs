// audit: canonical form of a gate-value set under input permutations (same convention as
// betT/vscanon.cpp: apply permutation to bit positions, sort values, take lex-min vector).
// usage: vsc m < lines of hex values (m-variable layout)  -> canonical line per input line
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int main(int argc, char **argv) {
    int n = atoi(argv[1]); int pi[16][16]; int k = n;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) pi[a][b] = pi[b][a] = k++;
    int NB = k; vector<int> perm(n); iota(perm.begin(), perm.end(), 0); vector<vector<int>> bms;
    do { vector<int> bm(NB); for (int j = 0; j < n; j++) bm[j] = perm[j];
         for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) bm[pi[a][b]] = pi[perm[a]][perm[b]];
         bms.push_back(bm); } while (next_permutation(perm.begin(), perm.end()));
    string line;
    while (getline(cin, line)) {
        istringstream is(line); vector<u64> vs; string h; while (is >> h) vs.push_back(stoull(h, nullptr, 16));
        vector<u64> best;
        for (auto &bm : bms) { vector<u64> t; for (u64 v : vs) { u64 r = 0; for (int i = 0; i < NB; i++) if (v >> i & 1) r |= 1ULL << bm[i]; t.push_back(r); }
            sort(t.begin(), t.end()); if (best.empty() || t < best) best = t; }
        for (size_t i = 0; i < best.size(); i++) printf("%s%llx", i ? " " : "", (unsigned long long)best[i]); printf("\n");
    }
}
