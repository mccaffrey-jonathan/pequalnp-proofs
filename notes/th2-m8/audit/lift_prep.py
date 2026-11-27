"""Audit: Case-A positive controls.  For each circuit (gate lists, n inputs, output last) and each
input pair {k,l}, count gates collapsed under x_k = x_l = 0 (restricted vector on the weight<=2
points of the remaining cube is 0 or equals that of an earlier wire).  For pairs with exactly
`target` collapses, relabel k -> n-2, l -> n-1 (others keep their order as 0..n-3) and write
  relabelled circuit   -> <out>_circ.txt
  V0 (non-collapsed restricted vectors, (n-2)-variable layout, hex) -> <out>_v0.txt
usage: lift_prep.py n target infile outprefix"""
import sys, json, itertools
from collections import Counter

n, target, inf, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
pts = [(j,) for j in range(n)] + list(itertools.combinations(range(n), 2))

def vectors(gates):
    w = [sum(1 << k for k, p in enumerate(pts) if j in p) for j in range(n)]
    for op, (a, b) in gates:
        w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    return w

def collapse(gates, Z):
    w = vectors(gates)
    keep = [k for k, p in enumerate(pts) if not set(p) & set(Z)]
    def r(v):
        return tuple(k for k in keep if v >> k & 1)
    seen = set(r(x) for x in w[:n]) | {()}
    col = 0; V = []
    for x in w[n:]:
        rx = r(x)
        if rx in seen:
            col += 1
        else:
            seen.add(rx); V.append(x)
    return col, V

hist = Counter(); nout = 0
fc = open(outp + '_circ.txt', 'w'); fv = open(outp + '_v0.txt', 'w')
for line in open(inf):
    line = line.strip()
    if '[[' not in line:
        continue
    g = json.loads(line[line.index('[['):])
    best = 0
    for Z in itertools.combinations(range(n), 2):
        col, V = collapse(g, Z)
        best = max(best, col)
        if col != target:
            continue
        k, l = Z
        others = [j for j in range(n) if j not in Z]
        perm = {j: i for i, j in enumerate(others)}; perm[k] = n - 2; perm[l] = n - 1
        def m(x):
            return perm[x] if x < n else x
        g2 = [[op, [m(a), m(b)]] for op, (a, b) in g]
        col2, V2 = collapse(g2, (n - 2, n - 1))
        assert col2 == target
        # map V2 (n-var layout) to (n-2)-var layout
        m2 = n - 2
        ptsm = [(j,) for j in range(m2)] + list(itertools.combinations(range(m2), 2))
        idx = {p: i for i, p in enumerate(ptsm)}
        hexes = []
        for v in V2:
            r = 0
            for kk, p in enumerate(pts):
                if v >> kk & 1 and p in idx:
                    r |= 1 << idx[p]
            hexes.append('%x' % r)
        fc.write(json.dumps(g2) + '\n'); fv.write(' '.join(hexes) + '\n'); nout += 1
    hist[best] += 1
print('max pair-collapse histogram over circuits:', dict(sorted(hist.items())), '; case-A instances written:', nout, file=sys.stderr)
