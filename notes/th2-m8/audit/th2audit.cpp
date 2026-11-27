// th2audit: AUDIT COPY of betT/th2dfs11.cpp with (1) switches that disable single rules and
// (2) a forced-path mode that replays a given gate list and reports the first rule that rejects it.
// The search logic is unchanged when no switch is set (checked by node counts against th2dfs11).
// switches (environment): NOZ NOD NOS NOP NOE NOG NOF NOT (zero-item accounting, demand, separation,
//   potential, exact endgame, greedy order, first-use order, transpositions); budgets off = maxlevel 0.
//   BUMP=k adds k to every budget (mutation), BUMPZ=k adds k only to |Z|=1 budgets.
// forced mode: FORCE=file (one gate list per line, optional "circuit " prefix); prints per line
//   ACCEPT or REJECT depth=<i> rule=<name>.
// usage: th2audit n s maxlevel worker nworkers splitdepth maxsol [m=v,...]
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
static const int ZW = 4;
static u64 val[64];
static int G_op[64], G_a[64], G_b[64];
static int usedc[64];
static u64 zeroSet[64][ZW];
static int cnt[256], zc[256];
static int unusedItems;
static u64 SINGLES, reqMask[16], trans[16];
static int demand[16], demandCount;
static long long nodes = 0, sols = 0, maxsol = 1;
static long long depthNodes[64];
static int worker = 0, nworkers = 1, splitdepth = -1;
static long long splitctr = 0;
static vector<string> found;
static bool NOZ, NOD, NOS, NOP, NOE, NOG, NOF, NOT;
static int BUMP = 0, BUMPZ = 0;
// forced mode
static bool FORCED = false;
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
            Zbudget[nZ] = s - Mval[m] + BUMP + (sz == 1 ? BUMPZ : 0);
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

static inline int ZC(int z) { return NOZ ? 0 : zc[z]; }

static inline bool isReadable(int w) {
    int unused = usedc[w] == 0 || (w < n && demand[w]);
    for (int t = 0; t < ZW; t++) {
        u64 m = zeroSet[w][t];
        while (m) {
            int z = (t << 6) + __builtin_ctzll(m);
            m &= m - 1;
            if (cnt[z] + ZC(z) - unused + 1 > Zbudget[z]) return false;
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
    if (g == 0) { rej(i, "W1-zero"); return false; }
    if (i == s - 1) { if (g != TARGET) { rej(i, "W1-lastNotTarget"); return false; } }
    else if (g == TARGET) { rej(i, "W1-earlyTarget"); return false; }
    for (int w = 0; w < W; w++)
        if (val[w] == g) { rej(i, "W1-duplicate"); return false; }
    int aUn = usedc[a] == 0, bUn = usedc[b] == 0;
    int newUnused = unusedItems + 1 - aUn - bUn;
    int remaining = s - 1 - i;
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
    if (i == s - 1 || !NOP) {
        // at the last gate this is W1 (every other item read, every demand met); before it, rule P
        if (newUnused + demandCount + dDa + dDb - 1 > remaining) { rej(i, i == s - 1 ? "W1/D-final" : "P-potential"); return false; }
    }
    if (i == s - 2 && !NOE) {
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
    int cn = 0;
    for (int z = 0; z < nZ; z++) {
        u64 kp = Zkeep[z];
        u64 gr = g & kp;
        u64 ar = va & kp, br = vb & kp;
        int dz = (gr == 0) - (aUn && ar == 0) - (bUn && br == 0);
        if (a < n && (Zbits[z] >> a & 1)) dz += dDa;
        if (b < n && (Zbits[z] >> b & 1)) dz += dDb;
        if (NOZ) dz = 0;
        bool col = false;
        if (gr == 0 || gr == ar || gr == br) col = true;
        else {
            for (int w = 0; w < W; w++)
                if ((val[w] & kp) == gr) { col = true; break; }
        }
        if (cnt[z] + col + ZC(z) + dz > Zbudget[z]) {
            rej(i, cnt[z] + col > Zbudget[z] ? "B-budget" : "Z-zeroitems");
            for (int t = 0; t < cn; t++) { int zz = colList[i][t]; cnt[zz]--; }
            return false;
        }
        if (col) { cnt[z]++; colList[i][cn++] = z; }
    }
    colN[i] = cn;
    val[W] = g; G_op[W] = op; G_a[W] = a; G_b[W] = b; usedc[W] = 0;
    computeZeroSet(W);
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
    bool lx = NOT || lexOK(i, u2);
    bool sp = lx && (NOS || separable(W + 1));
    if (!lx) rej(i, "T-transposition");
    else if (!sp) rej(i, "S-separation");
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
    int need = unusedItems + demandCount - (s - 1 - i);
    if (!NOP && need > 2) { rej(i, "P-need>2"); return; }
    for (int a = 0; a < W; a++) {
        if (FORCED && a != Fa[i]) continue;
        if (!NOF && a < n && a > u) { rej(i, "F-firstuse"); continue; }
        for (int b = a + 1; b < W; b++) {
            if (FORCED && b != Fb[i]) continue;
            if (!NOF && b < n && !(b < u || (b == u && a < u) || (a == u && b == u + 1))) { rej(i, "F-firstuse"); continue; }
            if (!NOP && need > 0 && (usedc[a] == 0 || (a < n && demand[a])) + (usedc[b] == 0 || (b < n && demand[b])) < need) { rej(i, "P-needfilter"); continue; }
            int r = (b >= n) ? (b - n + 1) : 0;
            for (int op = 0; op < 2; op++) {
                if (FORCED && op != Fop[i]) continue;
                bool bad = false;
                if (!NOG)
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
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: n s maxlevel worker nworkers splitdepth maxsol [m=v,...]\n"); return 1; }
    n = atoi(argv[1]); s = atoi(argv[2]);
    if (argc > 3) maxlevel = atoi(argv[3]);
    if (argc > 6) { worker = atoi(argv[4]); nworkers = atoi(argv[5]); splitdepth = atoi(argv[6]); }
    if (argc > 7) maxsol = atoll(argv[7]);
    NOZ = getenv("NOZ"); NOD = getenv("NOD"); NOS = getenv("NOS"); NOP = getenv("NOP");
    NOE = getenv("NOE"); NOG = getenv("NOG"); NOF = getenv("NOF"); NOT = getenv("NOT");
    if (getenv("BUMP")) BUMP = atoi(getenv("BUMP"));
    if (getenv("BUMPZ")) BUMPZ = atoi(getenv("BUMPZ"));
    for (int m = 0; m < 20; m++) Mval[m] = -1;
    int Mk[] = {0, 0, 1, 4, 7, 10, 13, 16};
    for (int m = 2; m <= 7; m++) Mval[m] = Mk[m];
    if (argc > 8) {
        char *p = argv[8];
        while (*p) { int m, v, k; if (sscanf(p, "%d=%d%n", &m, &v, &k) != 2) break; Mval[m] = v; p += k; if (*p == ',') p++; }
    }
    setup();
    fprintf(stderr, "flags NOZ=%d NOD=%d NOS=%d NOP=%d NOE=%d NOG=%d NOF=%d NOT=%d BUMP=%d BUMPZ=%d nZ=%d\n",
            NOZ, NOD, NOS, NOP, NOE, NOG, NOF, NOT, BUMP, BUMPZ, nZ);
    if (getenv("FORCE")) {
        FORCED = true;
        ifstream in(getenv("FORCE"));
        string line;
        long long acc = 0, rejn = 0;
        map<string, int> rc;
        while (getline(in, line)) {
            size_t p0 = line.find("[[");
            if (p0 == string::npos) continue;
            int k = 0; size_t p = p0;
            while ((p = line.find("[\"", p)) != string::npos) {
                Fop[k] = line.compare(p + 2, 2, "or") == 0;
                size_t q = line.find('[', p + 2);
                sscanf(line.c_str() + q, "[%d, %d]", &Fa[k], &Fb[k]);
                if (Fa[k] > Fb[k]) swap(Fa[k], Fb[k]);
                k++; p = q;
            }
            if (k != s) { printf("SKIP size %d\n", k); continue; }
            resetState(); found.clear(); sols = 0; maxsol = 1; reason = "none"; reasonDepth = -1;
            dfs(0);
            if (sols) { acc++; printf("ACCEPT\n"); }
            else { rejn++; rc[reason]++; printf("REJECT depth=%d rule=%s %s\n", reasonDepth, reason, line.c_str() + p0); }
        }
        printf("forced: accepted=%lld rejected=%lld\n", acc, rejn);
        for (auto &e : rc) printf("  rule %s: %d\n", e.first.c_str(), e.second);
        return 0;
    }
    resetState();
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
