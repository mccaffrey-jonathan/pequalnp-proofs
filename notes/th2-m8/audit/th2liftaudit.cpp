// th2lift (case A of the pair split): lift an optimal T_2^{n-2} circuit by two inputs.
// Base search: th2dfs11: exhaustive search for monotone fan-in-2 AND/OR circuits computing T_2^n with s gates.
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
// lift mode: Z0 = {n-2, n-1}; the gates that do not collapse under Z0 must have restricted
// vectors exactly V0 (the gate vectors of a given optimal circuit on inputs 0..n-3), each once.
static int Z0 = -1;
static u64 V0[64]; static int V0n = 0; static u64 taken = 0;
static long long nodes = 0, sols = 0, maxsol = 1;
static long long depthNodes[64];
static int worker = 0, nworkers = 1, splitdepth = -1;
static long long splitctr = 0;
static vector<string> found;
// AUDIT: forced-path mode (FORCE=file, line i = gate list paired with line i of the value-set file)
static bool FORCED = false;
static bool NOZ, NOD, NOS, NOE, NOL2, NOF67;  // AUDIT ablation switches (env)
static int Fop[64], Fa[64], Fb[64];
static const char *reason = "none";
static int reasonDepth = -1;
static inline void rej(int i, const char *r) { if (FORCED && i >= reasonDepth) { reason = r; reasonDepth = i; } }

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
            if (cnt[z] + (NOZ ? 0 : zc[z]) - unused + 1 > Zbudget[z]) return false;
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

// only the transposition (n-2 n-1) is a symmetry once inputs 0..n-3 are labelled by V0
static inline bool lexOK2(int i) {
    int j = n - 2, k = n - 1;
    if (usedc[j] == 0 || usedc[k] == 0) return true;
    for (int t = 0; t <= i; t++) {
        int w = n + t;
        int a = G_a[w], b = G_b[w];
        int a2 = a == j ? k : a == k ? j : a;
        int b2 = b == j ? k : b == k ? j : b;
        if (a2 > b2) { int x = a2; a2 = b2; b2 = x; }
        if (a2 != a) return a2 > a;
        if (b2 != b) return b2 > b;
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
    if (g == 0) { rej(i, "W1-zero"); return false; }
    if (i == s - 1) { if (g != TARGET) { rej(i, "W1-last"); return false; } }
    else if (g == TARGET) { rej(i, "W1-early"); return false; }
    for (int w = 0; w < W; w++)
        if (val[w] == g) { rej(i, "W1-dup"); return false; }
    int liftIdx = -1;
    {
        u64 kp = Zkeep[Z0];
        u64 gr = g & kp;
        bool col = (gr == 0) || gr == (va & kp) || gr == (vb & kp);
        for (int w = 0; w < W && !col; w++)
            if ((val[w] & kp) == gr) col = true;
        if (!col) {
            for (int t = 0; t < V0n; t++)
                if (V0[t] == gr && !(taken >> t & 1)) { liftIdx = t; break; }
            if (liftIdx < 0) { rej(i, "LIFT-notInV0"); return false; }
        }
    }
    int aUn = usedc[a] == 0, bUn = usedc[b] == 0;
    int newUnused = unusedItems + 1 - aUn - bUn;
    int remaining = s - 1 - i;
    // demand changes of input operands
    int dDa = 0, dDb = 0, nDa = 0, nDb = 0;
    u64 nTa = 0, nTb = 0;
    if (a < n) {
        nTa = trans[a] | (op ? (~vb & SINGLES) : (vb & SINGLES));
        nDa = NOD ? 0 : (nTa & reqMask[a]) != reqMask[a];
        dDa = nDa - (aUn ? 0 : demand[a]);
    }
    if (b < n) {
        nTb = trans[b] | (op ? (~va & SINGLES) : (va & SINGLES));
        nDb = NOD ? 0 : (nTb & reqMask[b]) != reqMask[b];
        dDb = nDb - (bUn ? 0 : demand[b]);
    }
    if (newUnused + demandCount + dDa + dDb - 1 > remaining) { rej(i, "P-potential"); return false; }
    if (i == s - 2 && !NOE) {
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
        if (pend > 1) { rej(i, "E-pend"); return false; }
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
        if (!ok) { rej(i, "E-nocompletion"); return false; }
    }
    if (i == s - 2 && !NOE) {
        bool okOr = (g & ~PAIRS) == 0, okAnd = (g & PAIRS) == PAIRS;
        if (!okOr && !okAnd) { rej(i, "E-shape"); return false; }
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
        if (NOZ) dz = -zc[z];
        bool col = false;
        if (gr == 0 || gr == ar || gr == br) col = true;
        else {
            for (int w = 0; w < W; w++)
                if ((val[w] & kp) == gr) { col = true; break; }
        }
        if (cnt[z] + col + zc[z] + dz > Zbudget[z]) {
            rej(i, cnt[z] + col > Zbudget[z] ? "B-budget" : "Z-zeroitems");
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
    if (liftIdx >= 0) taken |= 1ULL << liftIdx;
    bool lx = NOL2 || lexOK2(i), sp = lx && (NOS || separable(W + 1));
    if (!lx) rej(i, "T-lexOK2"); else if (!sp) rej(i, "S-separation");
    if (lx && sp) {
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
    if (liftIdx >= 0) taken &= ~(1ULL << liftIdx);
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
    if (need > 2) { rej(i, "P-need>2"); return; }
    bool used6 = usedc[n - 2] > 0;
    for (int a = 0; a < W; a++) {
        if (FORCED && a != Fa[i]) continue;
        if (!NOF67 && a == n - 1 && !used6) { rej(i, "F-67"); continue; }
        for (int b = a + 1; b < W; b++) {
            if (FORCED && b != Fb[i]) continue;
            if (!NOF67 && b == n - 1 && !used6 && a != n - 2) { rej(i, "F-67"); continue; }
            if (need > 0 && (usedc[a] == 0 || (a < n && demand[a])) + (usedc[b] == 0 || (b < n && demand[b])) < need) { rej(i, "P-needfilter"); continue; }
            // greedy lex-min topological order: the gate is ready from time r on, so every gate
            // placed at a position t in [r, i) must have a smaller key.
            int r = (b >= n) ? (b - n + 1) : 0;
            for (int op = 0; op < 2; op++) {
                if (FORCED && op != Fop[i]) continue;
                bool bad = false;
                for (int t = r; t < i && !bad; t++) {
                    int w2 = n + t;
                    int ta = G_a[w2], tb = G_b[w2], to = G_op[w2];
                    if (a < ta || (a == ta && (b < tb || (b == tb && op <= to)))) bad = true;
                }
                if (bad) { rej(i, "G-greedy"); continue; }
                if (tryGate(i, op, a, b)) return;
            }
        }
    }
}

static void resetState() {
    for (int j = 0; j < n; j++) { val[j] = PTS[j]; usedc[j] = 0; computeZeroSet(j); }
    memset(cnt, 0, sizeof cnt);
    memset(zc, 0, sizeof zc);
    for (int j = 0; j < n; j++)
        for (int t = 0; t < ZW; t++) { u64 m = zeroSet[j][t]; while (m) { zc[(t << 6) + __builtin_ctzll(m)]++; m &= m - 1; } }
    unusedItems = n;
    demandCount = 0;
    for (int j = 0; j < n; j++) { trans[j] = 0; demand[j] = 0; }
    taken = 0;
    found.clear();
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: th2lift n s maxlevel valsetfile worker nworkers [m=v,...] [z0budget]\n"); return 1; }
    n = atoi(argv[1]); s = atoi(argv[2]); maxlevel = atoi(argv[3]);
    const char *vf = argv[4];
    worker = atoi(argv[5]); nworkers = atoi(argv[6]);
    NOZ = getenv("NOZ"); NOD = getenv("NOD"); NOS = getenv("NOS"); NOE = getenv("NOE"); NOL2 = getenv("NOL2"); NOF67 = getenv("NOF67");
    fprintf(stderr, "flags NOZ=%d NOD=%d NOS=%d NOE=%d NOL2=%d NOF67=%d\n", NOZ, NOD, NOS, NOE, NOL2, NOF67);
    for (int m = 0; m < 20; m++) Mval[m] = -1;
    int Mk[] = {0, 0, 1, 4, 7, 10, 13, 16};
    for (int m = 2; m <= 7; m++) Mval[m] = Mk[m];
    if (argc > 7) {
        char *p = argv[7];
        while (*p) { int m, v, k; if (sscanf(p, "%d=%d%n", &m, &v, &k) != 2) break; Mval[m] = v; p += k; if (*p == ',') p++; }
    }
    int z0budgetArg = argc > 8 ? atoi(argv[8]) : -1;
    if (maxlevel < 2) { fprintf(stderr, "need maxlevel >= 2\n"); return 1; }
    setup();
    for (int z = 0; z < nZ; z++) if (Zbits[z] == ((1 << (n - 2)) | (1 << (n - 1)))) Z0 = z;
    if (Z0 < 0) { fprintf(stderr, "no Z0\n"); return 1; }
    int defaultBudget = Zbudget[Z0];
    // bit map from (n-2)-variable point layout to n-variable layout
    int m2 = n - 2;
    vector<int> mapBit;
    for (int j = 0; j < m2; j++) mapBit.push_back(j);
    {
        int pi[16][16]; int k = n;
        for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) pi[a][b] = k++;
        for (int a = 0; a < m2; a++) for (int b = a + 1; b < m2; b++) mapBit.push_back(pi[a][b]);
    }
    FILE *f = fopen(vf, "r");
    if (!f) { fprintf(stderr, "cannot open %s\n", vf); return 1; }
    char line[4096];
    FILE *ff = getenv("FORCE") ? fopen(getenv("FORCE"), "r") : nullptr; FORCED = ff != nullptr;
    char fline[8192];
    long long lineNo = -1, done = 0, satLines = 0, totalNodes = 0;
    auto t0 = chrono::steady_clock::now();
    while (fgets(line, sizeof line, f)) {
        lineNo++;
        if (FORCED) { if (!fgets(fline, sizeof fline, ff)) break; int k = 0; char *p = strstr(fline, "[["); while (p && (p = strstr(p, "[\""))) { Fop[k] = strncmp(p + 2, "or", 2) == 0; char *q = strchr(p + 2, '['); sscanf(q, "[%d, %d]", &Fa[k], &Fb[k]); if (Fa[k] > Fb[k]) swap(Fa[k], Fb[k]); k++; p = q; } reason = "none"; reasonDepth = -1; }
        if (lineNo % nworkers != worker) continue;
        V0n = 0;
        char *p = line;
        while (*p) {
            while (*p == ' ' || *p == '\n' || *p == '\r') p++;
            if (!*p) break;
            unsigned long long v6 = strtoull(p, &p, 16);
            u64 v8 = 0;
            for (int bi = 0; bi < (int)mapBit.size(); bi++) if (v6 >> bi & 1) v8 |= 1ULL << mapBit[bi];
            V0[V0n++] = v8;
        }
        Zbudget[Z0] = z0budgetArg >= 0 ? z0budgetArg : min(defaultBudget, s - V0n);
        if (s - V0n > defaultBudget) { done++; continue; }  // cannot have that many collapses
        resetState();
        nodes = 0; sols = 0; maxsol = 1;
        dfs(0);
        totalNodes += nodes;
        done++;
        if (FORCED) printf("%s depth=%d rule=%s\n", sols ? "ACCEPT" : "REJECT", sols ? -1 : reasonDepth, sols ? "-" : reason);
        if (sols) {
            satLines++;
            printf("line %lld SAT nodes=%lld\n", lineNo, nodes);
            for (auto &c : found) printf("circuit %s\n", c.c_str());
            fflush(stdout);
        }
        if (done % 200 == 0) {
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            fprintf(stderr, "lines_done=%lld lastline=%lld totalNodes=%lld sat=%lld time=%.1fs\n", done, lineNo, totalNodes, satLines, dt);
            fflush(stderr);
        }
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("lift n=%d s=%d maxlevel=%d file=%s worker=%d/%d lines=%lld totalNodes=%lld satLines=%lld time=%.2fs result=%s\n",
           n, s, maxlevel, vf, worker, nworkers, done, totalNodes, satLines, dt, satLines ? "SAT" : "UNSAT");
    return 0;
}
