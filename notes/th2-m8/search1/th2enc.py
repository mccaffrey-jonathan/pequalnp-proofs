"""SAT encoding: is there a monotone fan-in-2 AND/OR circuit with s gates computing T_2^n?

Semantics are taken only on the points of weight 1 and 2 (the zero point is 0 for every wire,
since there are no constants).  By the Lean lemma th2_extend, a monotone circuit that is 0 on all
weight-1 points and 1 on all weight-2 points computes T_2^n on every input, so this is exact.

WLOG properties of a minimum circuit (each is justified in RESULT.md):
  * every gate reads two distinct earlier wires a < b;
  * all n + s wire vectors (restricted to the points) are pairwise distinct and nonzero;
  * every input and every non-output gate is used; the output is the last gate;
  * symmetry breaking (all implied by taking the lex-min key sequence over the orbit of
    input permutations x topological re-orderings, key = (a, b, op) with AND < OR):
      - adjacent gates i, i+1 with i+1 not reading wire n+i have key_i < key_{i+1};
      - first use of input j-1 is no later than first use of input j;
      - hence gate 0 = (x0, x1).
"""
import itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType


# exact (proven) values of M(m) used as lower bounds by the restriction constraints:
# M(2)=1, M(3)=4, M(4)=7 (classical / re-checked here), M(5)=10, M(6)=13, M(7)=16 (Lean-merged)
LB = {2: 1, 3: 4, 4: 7, 5: 10, 6: 13, 7: 16}


class Enc:
    def __init__(self, n, s, sym_adj=True, sym_inp=True, distinct=True, card='seqcounter',
                 mono_redundant=True, restrict_levels=0, lb=None):
        if lb:
            LB.update(lb)
        self.n, self.s = n, s
        self.pool = IDPool()
        self.cl = []
        pts = [(j,) for j in range(n)] + list(itertools.combinations(range(n), 2))
        self.pts = pts
        P = len(pts)
        self.P = P
        V = lambda *k: self.pool.id(k)
        self.V = V
        cl = self.cl
        W = n + s
        # candidate pairs per gate, in global lex order of (a, b)
        self.pairs = []
        for i in range(s):
            m = n + i
            pr = [(a, b) for a in range(m) for b in range(a + 1, m)]
            if i == 0:
                pr = [(0, 1)]
            self.pairs.append(pr)
        sel = {}
        for i in range(s):
            for (a, b) in self.pairs[i]:
                sel[i, a, b] = V('sel', i, a, b)
            lits = [sel[i, a, b] for (a, b) in self.pairs[i]]
            if card == 'seqcounter':
                cl += CardEnc.equals(lits=lits, bound=1, vpool=self.pool,
                                     encoding=EncType.seqcounter).clauses
            else:
                cl.append(lits)
                cl += CardEnc.atmost(lits=lits, bound=1, vpool=self.pool,
                                     encoding=EncType.ladder).clauses
        self.sel = sel

        def inval(j, p):
            return j in pts[p]
        self.inval = inval

        def val(w, p):
            if w < n:
                return inval(w, p)
            return V('val', w - n, p)
        self.val = val

        def C(*lits):
            out = []
            for l in lits:
                if l is True:
                    return
                if l is False:
                    continue
                out.append(l)
            cl.append(out)
        neg = lambda x: (not x) if isinstance(x, bool) else -x

        # gate semantics; op var o_i true = OR, false = AND
        for (i, a, b), sv in sel.items():
            o = V('op', i)
            for p in range(P):
                v = V('val', i, p)
                va, vb = val(a, p), val(b, p)
                # AND (o false)
                C(-sv, o, -v, va); C(-sv, o, -v, vb); C(-sv, o, v, neg(va), neg(vb))
                # OR (o true)
                C(-sv, -o, v, neg(va)); C(-sv, -o, v, neg(vb)); C(-sv, -o, -v, va, vb)
        # output
        for p in range(P):
            tgt = len(pts[p]) == 2
            cl.append([V('val', s - 1, p) if tgt else -V('val', s - 1, p)])
        # every non-output gate used
        for i in range(s - 1):
            w = n + i
            cl.append([sv for (j, a, b), sv in sel.items() if j > i and (a == w or b == w)])
        # every input used
        for j in range(n):
            cl.append([sv for (i, a, b), sv in sel.items() if a == j or b == j])
        # redundant monotonicity: singleton j on -> every pair containing j on
        if mono_redundant:
            pidx = {pt: k for k, pt in enumerate(pts)}
            for i in range(s):
                for j in range(n):
                    for k in range(n):
                        if k != j:
                            cl.append([-V('val', i, pidx[(j,)]), V('val', i, pidx[tuple(sorted((j, k)))])])
        if distinct:
            for i in range(s):
                cl.append([V('val', i, p) for p in range(P)])  # nonzero
                for j in range(n):  # differs from input j
                    cl.append([-V('val', i, p) if inval(j, p) else V('val', i, p) for p in range(P)])
                for i2 in range(i + 1, s):
                    ds = []
                    for p in range(P):
                        d = V('dif', i, i2, p)
                        ds.append(d)
                        cl.append([-d, V('val', i, p), V('val', i2, p)])
                        cl.append([-d, -V('val', i, p), -V('val', i2, p)])
                    cl.append(ds)
        # restriction (gate-elimination) constraints: zeroing the inputs in Z leaves a circuit
        # for T_2 on n-|Z| inputs, whose size (= gates whose restricted vector is a new nonzero
        # non-input vector) is >= LB[n-|Z|].  c[Z,i] is forced true when gate i collapses.
        self.restrict_levels = restrict_levels
        if restrict_levels and distinct:
            for k in range(1, restrict_levels + 1):
                m_left = n - k
                if m_left < 2 or m_left not in LB:
                    continue
                bound = s - LB[m_left]
                if bound < 0:
                    cl.append([])
                    continue
                for Z in itertools.combinations(range(n), k):
                    Zs = set(Z)
                    keep = [p for p in range(P) if not (Zs & set(pts[p]))]
                    cs = []
                    for i in range(s):
                        c = V('col', Z, i)
                        cs.append(c)
                        cl.append([c] + [V('val', i, p) for p in keep])  # zero
                        for j in range(n):
                            if j in Zs:
                                continue
                            cl.append([c] + [-V('val', i, p) if inval(j, p) else V('val', i, p)
                                             for p in keep])
                        for i0 in range(i):
                            cl.append([c] + [V('dif', i0, i, p) for p in keep])
                    if bound < s:
                        cl += CardEnc.atmost(lits=cs, bound=bound, vpool=self.pool,
                                             encoding=EncType.seqcounter).clauses
        if sym_adj:
            for i in range(s - 1):
                pr = self.pairs[i]
                m = len(pr)
                # ge[x] <- sel at position >= x (one direction suffices)
                ge = [None] + [V('ge', i, x) for x in range(1, m)]
                for x in range(1, m):
                    a, b = pr[x]
                    cl.append([-sel[i, a, b], ge[x]])
                    if x > 1:
                        cl.append([-ge[x], ge[x - 1]])
                for x, (a, b) in enumerate(pr):
                    if (i + 1, a, b) not in sel:
                        continue
                    s2 = sel[i + 1, a, b]
                    if x + 1 < m:
                        cl.append([-s2, -ge[x + 1]])
                    if (i, a, b) in sel:
                        s1 = sel[i, a, b]
                        cl.append([-s1, -s2, -V('op', i)])      # gate i AND
                        cl.append([-s1, -s2, V('op', i + 1)])   # gate i+1 OR
        if sym_inp:
            for i in range(s):
                for j in range(n):
                    U = V('U', j, i)
                    users = [sv for (g, a, b), sv in sel.items() if g == i and (a == j or b == j)]
                    for sv in users:
                        cl.append([-sv, U])
                    if i > 0:
                        cl.append([-V('U', j, i - 1), U])
                        cl.append([-U, V('U', j, i - 1)] + users)
                    else:
                        cl.append([-U] + users)
                    if j > 0:
                        cl.append([-U, V('U', j - 1, i)])

    def decode(self, model):
        m = set(l for l in model if l > 0)
        gates = []
        for i in range(self.s):
            op = 'or' if self.V('op', i) in m else 'and'
            ab = [(a, b) for (a, b) in self.pairs[i] if self.sel[i, a, b] in m]
            assert len(ab) == 1, ab
            gates.append((op, list(ab[0])))
        return gates


def eval_circuit(n, gates, x):
    w = list(x)
    for op, (a, b) in gates:
        w.append((w[a] and w[b]) if op == 'and' else (w[a] or w[b]))
    return w[-1]


def check_th2(n, gates):
    """direct evaluation on all 2^n inputs; returns True iff it computes T_2^n and is monotone2"""
    if not all(op in ('and', 'or') and len(ab) == 2 and ab[0] < n + k and ab[1] < n + k
               for k, (op, ab) in enumerate(gates)):
        return False
    for bits in range(1 << n):
        x = [bool(bits >> j & 1) for j in range(n)]
        if eval_circuit(n, gates, x) != (sum(x) >= 2):
            return False
    return True


def chain(n):
    """3n-5 chain: s_k = s_{k-1} | x_k, t_k = t_{k-1} | (s_{k-1} & x_k)"""
    g = []
    s, t = 0, None
    for k in range(1, n):
        g.append(('and', [s, k])); a = n + len(g) - 1
        if t is None:
            t = a
        else:
            g.append(('or', [t, a])); t = n + len(g) - 1
        if k < n - 1:
            g.append(('or', [s, k])); s = n + len(g) - 1
    return g
