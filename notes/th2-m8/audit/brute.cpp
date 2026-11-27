// brute.cpp (audit, written independently of betT): enumerate fan-in-2 AND/OR circuits on n inputs
// with s gates whose last gate computes T_2^n on ALL 2^n inputs.  Wire values are full truth tables.
// Constraints (all trivially WLOG for a minimum circuit): operands distinct; every wire value
// distinct and non-constant on the full truth table; every input and every non-output gate is read;
// output = last gate.  Pruning: only "unread items - 1 <= remaining gates" (each gate reads two
// wires and adds one).  Symmetry: mode 0 = none; mode 1 = greedy canonical topological order
// (a gate may not be placed after a ready gate with a larger key... implemented as: for each gate,
// every gate placed since it became ready has a smaller key) + inputs first read in index order.
// usage: brute n s mode  -> prints solutions as gate lists
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t T;
int n, s, mode; T tt[64]; int ga[64], gb[64], gop[64], rd[64];
long long nodes = 0, sols = 0; T TGT, ALL;
void rec(int i, int unread) {
    nodes++;
    int W = n + i;
    if (i == s) return;
    int firstUnreadInput = 0;
    while (firstUnreadInput < n && rd[firstUnreadInput]) firstUnreadInput++;
    for (int a = 0; a < W; a++)
        for (int b = a + 1; b < W; b++)
            for (int op = 0; op < 2; op++) {
                if (mode == 1) {
                    // inputs first read in index order
                    bool okf = true;
                    for (int x : {a, b}) if (x < n && !rd[x]) {
                        // x is new; all inputs below x must already be read, or be the other new operand
                        for (int y = 0; y < x; y++) if (!rd[y] && !(y == a && x == b)) okf = false;
                    }
                    if (!okf) continue;
                    int ready = max(a < n ? 0 : a - n + 1, b < n ? 0 : b - n + 1);
                    bool okg = true;
                    for (int t = ready; t < i; t++) {
                        // earlier-placed gate t must have a smaller key than (a,b,op)
                        if (make_tuple(ga[t], gb[t], gop[t]) > make_tuple(a, b, op)) { okg = false; break; }
                    }
                    if (!okg) continue;
                }
                T v = op ? (tt[a] | tt[b]) : (tt[a] & tt[b]);
                if (v == 0 || v == ALL) continue;
                bool dup = false;
                for (int w = 0; w < W; w++) if (tt[w] == v) { dup = true; break; }
                if (dup) continue;
                bool last = (i == s - 1);
                if (last != (v == TGT)) continue;
                int nu = unread - (rd[a] == 0) - (rd[b] == 0) + 1;  // includes the new gate
                int remaining = s - 1 - i;
                if (nu - 1 > remaining) continue;  // future gates each lower it by at most one, the last by two... (see below)
                tt[W] = v; ga[i] = a; gb[i] = b; gop[i] = op; rd[a]++; rd[b]++; rd[W] = 0;
                if (last) {
                    if (nu == 1) {  // only the output unread
                        sols++;
                        printf("[");
                        for (int k = 0; k < s; k++) printf("%s[\"%s\", [%d, %d]]", k ? ", " : "", gop[k] ? "or" : "and", ga[k], gb[k]);
                        printf("]\n");
                    }
                } else rec(i + 1, nu);
                rd[a]--; rd[b]--;
            }
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); s = atoi(argv[2]); mode = atoi(argv[3]);
    int N = 1 << n; ALL = (N == 32) ? 0xffffffffu : ((1u << N) - 1);
    for (int j = 0; j < n; j++) { T m = 0; for (int x = 0; x < N; x++) if (x >> j & 1) m |= 1u << x; tt[j] = m; rd[j] = 0; }
    TGT = 0; for (int x = 0; x < N; x++) if (__builtin_popcount(x) >= 2) TGT |= 1u << x;
    rec(0, n);
    fprintf(stderr, "brute n=%d s=%d mode=%d nodes=%lld sols=%lld\n", n, s, mode, nodes, sols);
}
