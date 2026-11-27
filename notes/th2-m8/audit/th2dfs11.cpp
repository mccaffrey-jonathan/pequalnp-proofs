// th2dfs11: exhaustive search for monotone fan-in-2 AND/OR circuits computing T_2^n with s gates.
//
// Semantics are taken on the points of weight 1 and 2 only (bit j = e_j, then one bit per pair);
// by th2_extend a monotone circuit that is 0 on weight 1 and 1 on weight 2 computes T_2^n.
// The search enumerates gate sequences of a hypothetical MINIMUM circuit of size s (callers make
// sure s <= M(n) is the only case of interest, e.g. s = 2n+2 = 18 for n = 8 with M(8) >= 18 known).
// WLOG constraints (argued in RESULT.md):
//  (W1) all n+s wire vectors pairwise distinct and nonzero; output = last gate = target;
//       every input and every non-output gate is read by a later gate.
//  (W2) lex-min representative of the orbit under input permutations x topological orders, key of
//       a gate = (a,b,op), a<b wire indices, AND<OR. Implied consequences used here:
//       the gate order is the greedy lex-min topological order (every gate placed while a later
//       gate was already ready has a smaller key; adjacent independent gates are a special case); first use of input j-1 is not later than
//       first use of input j; no input transposition makes the key sequence smaller.
//  (B)  restriction budgets: for Z with 1<=|Z|<=maxlevel and n-|Z|>=2, zeroing Z leaves a circuit for
//       T_2^{n-|Z|} whose size is the number of gates that are not "collapsed" (restricted vector zero
//       or equal to the restricted vector of an earlier wire); hence #collapsed(Z) <= s - M(n-|Z|).
//  (Z)  zero items: an unused item (input or gate) whose vector is zero under Z must still be read;
//       each gate reading a zero item collapses under Z and lowers the number of unused zero items by
//       at most one, so the future adds >= zc(Z) collapses: cnt(Z) + zc(Z) <= budget(Z).
//  (S)  separation: the target must be a monotone (AND/OR) combination of the wires that can still
//       be read; an item that is zero under Z can be read only if cnt+zc-[unused]+1 <= budget.
//  (D)  demand: all dependence of the output on x_k flows through the gates reading x_k; for the
//       output to differ at e_l and e_k+e_l some read must transmit (OR read with partner 0 at e_l,
//       or AND read with partner 1 at e_l).  A used input whose reads do not transmit at every
//       l != k must be read again: it is treated like an unused zero item in (Z), (S) and (P).
//  (P)  potential: #unused items + #demanding inputs - 1 <= #remaining gates.
// usage: th2dfs5 n s maxlevel worker nworkers splitdepth maxsol
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;

static int n, s, NPAIR;
static u64 PTS[16], TARGET, PAIRS;
static int Mval[20];
static int maxlevel = 3;
static int nZ;
static u64 Zkeep[256];
static int Zbudget[256];
static int Zbits[256];
static const int ZW = 4;  // words of a Z-bitset
// state
static u64 val[64];
static int G_op[64], G_a[64], G_b[64];
static int usedc[64];
static u64 zeroSet[64][ZW];  // Z's under which the wire is zero
static int cnt[256], zc[256];
static int unusedItems;
static u64 SINGLES, reqMask[16], trans[16];
static int demand[16], demandCount;
static long long nodes = 0, sols = 0, maxsol = 1;
static long long depthNodes[64];
static int worker = 0, nworkers = 1, splitdepth = -1;
static long long splitctr = 0;
static vector<string> found;

static void setup() {
    NPAIR = n * (n - 1) / 2;
    int pairIndex[16][16];
    int k = n;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) pairIndex[a][b] = pairIndex[b][a] = k++;
    PAIRS = 0;
    for (int p = n; p < n + NPAIR; p++) PAIRS |= 1ULL << p;
    TARGET = PAIRS;
    SINGLES = (1ULL << n) - 1;
    for (int j = 0; j < n; j++) reqMask[j] = SINGLES & ~(1ULL << j);
    for (int j = 0; j < n; j++) {
        u64 m = 1ULL << j;
        for (int k2 = 0; k2 < n; k2++)
            if (k2 != j) m |= 1ULL << pairIndex[j][k2];
        PTS[j] = m;
    }
    nZ = 0;
    for (int sz = 1; sz <= maxlevel; sz++)
        for (int Z = 1; Z < (1 << n); Z++) {
            if (__builtin_popcount(Z) != sz) continue;
            int m = n - sz;
            if (m < 2 || Mval[m] < 0) continue;
            u64 rem = 0;
            for (int j = 0; j < n; j++)
                if (Z >> j & 1) rem |= PTS[j];
            if (nZ >= 256) { fprintf(stderr, "too many Z\n"); exit(1); }
            Zkeep[nZ] = ~rem;
            Zbudget[nZ] = s - Mval[m];
            Zbits[nZ] = Z;
            nZ++;
        }
}

static void computeZeroSet(int w) {
    for (int t = 0; t < ZW; t++) zeroSet[w][t] = 0;
    for (int z = 0; z < nZ; z++)
        if ((val[w] & Zkeep[z]) == 0) zeroSet[w][z >> 6] |= 1ULL << (z & 63);
}

static string circuitStr(int ng) {
    string r = "[";
    for (int i = 0; i < ng; i++) {
        int w = n + i;
        char buf[64];
        snprintf(buf, sizeof buf, "%s[\"%s\", [%d, %d]]", i ? ", " : "", G_op[w] ? "or" : "and", G_a[w], G_b[w]);
        r += buf;
    }
    return r + "]";
}

static inline bool isReadable(int w) {
    int unused = usedc[w] == 0 || (w < n && demand[w]);
    for (int t = 0; t < ZW; t++) {
        u64 m = zeroSet[w][t];
        while (m) {
            int z = (t << 6) + __builtin_ctzll(m);
            m &= m - 1;
            if (cnt[z] + zc[z] - unused + 1 > Zbudget[z]) return false;
        }
    }
    return true;
}

static inline bool separable(int W) {
    u64 cov[16];
    for (int j = 0; j < n; j++) cov[j] = 0;
    for (int w = 0; w < W; w++) {
        if (!isReadable(w)) continue;
        u64 v = val[w];
        for (int j = 0; j < n; j++)
            if (!(v >> j & 1)) cov[j] |= v;
    }
    for (int j = 0; j < n; j++)
        if ((cov[j] & PAIRS) != PAIRS) return false;
    return true;
}

static inline bool lexOK(int i, int u) {
    for (int j = 0; j < u; j++)
        for (int k = j + 1; k < u; k++) {
            for (int t = 0; t <= i; t++) {
                int w = n + t;
                int a = G_a[w], b = G_b[w];
                int a2 = a == j ? k : a == k ? j : a;
                int b2 = b == j ? k : b == k ? j : b;
                if (a2 > b2) { int x = a2; a2 = b2; b2 = x; }
                if (a2 != a) { if (a2 < a) return false; goto nextpair; }
                if (b2 != b) { if (b2 < b) return false; goto nextpair; }
            }
        nextpair:;
        }
    return true;
}

static void dfs(int i);

static int colList[64][256];
static int colN[64];

static inline bool tryGate(int i, int op, int a, int b) {
    int W = n + i;
    u64 va = val[a], vb = val[b];
    u64 g = op ? (va | vb) : (va & vb);
    if (g == 0) return false;
    if (i == s - 1) { if (g != TARGET) return false; }
    else if (g == TARGET) return false;
    for (int w = 0; w < W; w++)
        if (val[w] == g) return false;
    int aUn = usedc[a] == 0, bUn = usedc[b] == 0;
    int newUnused = unusedItems + 1 - aUn - bUn;
    int remaining = s - 1 - i;
    // demand changes of input operands
    int dDa = 0, dDb = 0, nDa = 0, nDb = 0;
    u64 nTa = 0, nTb = 0;
    if (a < n) {
        nTa = trans[a] | (op ? (~vb & SINGLES) : (vb & SINGLES));
        nDa = (nTa & reqMask[a]) != reqMask[a];
        dDa = nDa - (aUn ? 0 : demand[a]);
    }
    if (b < n) {
        nTb = trans[b] | (op ? (~va & SINGLES) : (va & SINGLES));
        nDb = (nTb & reqMask[b]) != reqMask[b];
        dDb = nDb - (bUn ? 0 : demand[b]);
    }
    if (newUnused + demandCount + dDa + dDb - 1 > remaining) return false;
    if (i == s - 2) {
        // exact endgame: the last gate reads g and one item c, and must consume every other
        // pending item (unused item or demanding input); it must equal the target.
        int forced = -1, pend = 0;
        for (int w = 0; w < W; w++) {
            if (w == a || w == b) {
                int dem = (w == a) ? nDa : nDb;
                if (w < n && dem) { pend++; forced = w; }
                continue;
            }
            if (usedc[w] == 0 || (w < n && demand[w])) { pend++; forced = w; }
        }
        if (pend > 1) return false;
        bool ok = false;
        if (pend == 1) {
            u64 c = val[forced];
            ok = ((g | c) == TARGET) || ((g & c) == TARGET);
        } else {
            for (int w = 0; w < W && !ok; w++) {
                u64 c = val[w];
                ok = ((g | c) == TARGET) || ((g & c) == TARGET);
            }
        }
        if (!ok) return false;
    }
    if (i == s - 2) {
        bool okOr = (g & ~PAIRS) == 0, okAnd = (g & PAIRS) == PAIRS;
        if (!okOr && !okAnd) return false;
    }
    // budgets with zero-item accounting
    int cn = 0;
    for (int z = 0; z < nZ; z++) {
        u64 kp = Zkeep[z];
        u64 gr = g & kp;
        u64 ar = va & kp, br = vb & kp;
        int dz = (gr == 0) - (aUn && ar == 0) - (bUn && br == 0);
        if (a < n && (Zbits[z] >> a & 1)) dz += dDa;
        if (b < n && (Zbits[z] >> b & 1)) dz += dDb;
        bool col = false;
        if (gr == 0 || gr == ar || gr == br) col = true;
        else {
            for (int w = 0; w < W; w++)
                if ((val[w] & kp) == gr) { col = true; break; }
        }
        if (cnt[z] + col + zc[z] + dz > Zbudget[z]) {
            for (int t = 0; t < cn; t++) { int zz = colList[i][t]; cnt[zz]--; }
            return false;
        }
        if (col) { cnt[z]++; colList[i][cn++] = z; }
    }
    colN[i] = cn;
    // commit
    val[W] = g; G_op[W] = op; G_a[W] = a; G_b[W] = b; usedc[W] = 0;
    computeZeroSet(W);
    // zc update: a, b leave the unused set; W enters
    for (int t = 0; t < ZW; t++) {
        u64 m;
        if (aUn) { m = zeroSet[a][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]--; m &= m - 1; } }
        if (bUn) { m = zeroSet[b][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]--; m &= m - 1; } }
        m = zeroSet[W][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]++; m &= m - 1; }
    }
    usedc[a]++; usedc[b]++;
    int saveU = unusedItems;
    unusedItems = newUnused;
    u64 sTa = a < n ? trans[a] : 0, sTb = b < n ? trans[b] : 0;
    int sDa = a < n ? demand[a] : 0, sDb = b < n ? demand[b] : 0;
    if (a < n) { trans[a] = nTa; demand[a] = nDa; }
    if (b < n) { trans[b] = nTb; demand[b] = nDb; }
    demandCount += dDa + dDb;
    for (int t = 0; t < ZW; t++) {
        u64 m;
        if (dDa) { m = zeroSet[a][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)] += dDa; m &= m - 1; } }
        if (dDb) { m = zeroSet[b][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)] += dDb; m &= m - 1; } }
    }
    bool stop = false;
    int u2 = 0;
    while (u2 < n && usedc[u2] > 0) u2++;
    if (lexOK(i, u2) && separable(W + 1)) {
        if (i == s - 1) {
            sols++;
            found.push_back(circuitStr(s));
            if (sols >= maxsol) stop = true;
        } else {
            bool mine = true;
            if (i == splitdepth) { mine = (splitctr % nworkers) == worker; splitctr++; }
            if (mine) { dfs(i + 1); if (sols >= maxsol) stop = true; }
        }
    }
    // undo
    for (int t = 0; t < ZW; t++) {
        u64 m;
        if (dDa) { m = zeroSet[a][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)] -= dDa; m &= m - 1; } }
        if (dDb) { m = zeroSet[b][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)] -= dDb; m &= m - 1; } }
    }
    demandCount -= dDa + dDb;
    if (a < n) { trans[a] = sTa; demand[a] = sDa; }
    if (b < n) { trans[b] = sTb; demand[b] = sDb; }
    unusedItems = saveU;
    usedc[a]--; usedc[b]--;
    for (int t = 0; t < ZW; t++) {
        u64 m;
        if (aUn) { m = zeroSet[a][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]++; m &= m - 1; } }
        if (bUn) { m = zeroSet[b][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]++; m &= m - 1; } }
        m = zeroSet[W][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]--; m &= m - 1; }
    }
    for (int t = 0; t < colN[i]; t++) cnt[colList[i][t]]--;
    return stop;
}

static void dfs(int i) {
    nodes++;
    depthNodes[i]++;
    if ((nodes & ((1LL << 24) - 1)) == 0) {
        fprintf(stderr, "nodes=%lld sols=%lld depth=%d splitctr=%lld\n", nodes, sols, i, splitctr);
        fflush(stderr);
    }
    int W = n + i;
    int u = 0;
    while (u < n && usedc[u] > 0) u++;
    int pa = -1, pb = -1, pop = -1;
    if (i > 0) { pa = G_a[W - 1]; pb = G_b[W - 1]; pop = G_op[W - 1]; }
    int need = unusedItems + demandCount - (s - 1 - i);
    if (need > 2) return;
    for (int a = 0; a < W; a++) {
        if (a < n && a > u) continue;
        for (int b = a + 1; b < W; b++) {
            if (b < n && !(b < u || (b == u && a < u) || (a == u && b == u + 1))) continue;
            if (need > 0 && (usedc[a] == 0 || (a < n && demand[a])) + (usedc[b] == 0 || (b < n && demand[b])) < need) continue;
            // greedy lex-min topological order: the gate is ready from time r on, so every gate
            // placed at a position t in [r, i) must have a smaller key.
            int r = (b >= n) ? (b - n + 1) : 0;
            for (int op = 0; op < 2; op++) {
                bool bad = false;
                for (int t = r; t < i && !bad; t++) {
                    int w2 = n + t;
                    int ta = G_a[w2], tb = G_b[w2], to = G_op[w2];
                    if (a < ta || (a == ta && (b < tb || (b == tb && op <= to)))) bad = true;
                }
                if (bad) continue;
                if (tryGate(i, op, a, b)) return;
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: n s maxlevel worker nworkers splitdepth maxsol [m=v,...]\n"); return 1; }
    n = atoi(argv[1]); s = atoi(argv[2]);
    if (argc > 3) maxlevel = atoi(argv[3]);
    if (argc > 6) { worker = atoi(argv[4]); nworkers = atoi(argv[5]); splitdepth = atoi(argv[6]); }
    if (argc > 7) maxsol = atoll(argv[7]);
    // exact values used as lower bounds (M(2..7) = 1,4,7,10,13,16), overridable
    for (int m = 0; m < 20; m++) Mval[m] = -1;
    int Mk[] = {0, 0, 1, 4, 7, 10, 13, 16};
    for (int m = 2; m <= 7; m++) Mval[m] = Mk[m];
    if (argc > 8) {
        char *p = argv[8];
        while (*p) { int m, v, k; if (sscanf(p, "%d=%d%n", &m, &v, &k) != 2) break; Mval[m] = v; p += k; if (*p == ',') p++; }
    }
    setup();
    for (int j = 0; j < n; j++) { val[j] = PTS[j]; usedc[j] = 0; computeZeroSet(j); }
    memset(cnt, 0, sizeof cnt);
    memset(zc, 0, sizeof zc);
    for (int j = 0; j < n; j++)
        for (int t = 0; t < ZW; t++) { u64 m = zeroSet[j][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]++; m &= m - 1; } }
    unusedItems = n;
    demandCount = 0;
    for (int j = 0; j < n; j++) { trans[j] = 0; demand[j] = 0; }
    for (int z = 0; z < nZ; z++)
        if (cnt[z] + zc[z] > Zbudget[z]) { printf("root infeasible\n"); }
    auto t0 = chrono::steady_clock::now();
    dfs(0);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("n=%d s=%d maxlevel=%d worker=%d/%d split=%d nodes=%lld sols=%lld time=%.2fs result=%s\n",
           n, s, maxlevel, worker, nworkers, splitdepth, nodes, sols, dt, sols ? "SAT" : "UNSAT");
    for (auto &c : found) printf("circuit %s\n", c.c_str());
    if (getenv("DEPTHS"))
        for (int i = 0; i < s; i++) printf("depth %d nodes %lld\n", i, depthNodes[i]);
    fflush(stdout);
    return 0;
}
