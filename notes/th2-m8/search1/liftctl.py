"""Positive control for th2lift: restricted non-collapsed value set of a known circuit."""
import sys, itertools, json
from verify_circuits import chain, grid
def vals(n, gates):
    pts = [(j,) for j in range(n)] + list(itertools.combinations(range(n), 2))
    inp = [sum(1 << k for k, p in enumerate(pts) if j in p) for j in range(n)]
    w = list(inp)
    for op, (a, b) in gates:
        w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    return pts, w
def restricted_set(n, gates, Z):
    pts, w = vals(n, gates)
    keep = [k for k, p in enumerate(pts) if not (set(p) & set(Z))]
    m = n - len(Z)
    # map kept points to m-var layout (Z are the last variables)
    pts_m = [(j,) for j in range(m)] + list(itertools.combinations(range(m), 2))
    idx = {p: i for i, p in enumerate(pts_m)}
    def r(v):
        return sum(1 << idx[pts[k]] for k in keep if v >> k & 1)
    seen = set(r(x) for x in w[:n]) | {0}
    V = []; col = 0
    for x in w[n:]:
        rx = r(x)
        if rx in seen:
            col += 1
        else:
            seen.add(rx); V.append(rx)
    return V, col
n = int(sys.argv[1]); which = sys.argv[2]
g = chain(n) if which == 'chain' else None
V, col = restricted_set(n, g, (n - 2, n - 1))
print(len(g), 'gates;', col, 'collapsed under last pair;', len(V), 'restricted values', file=sys.stderr)
print(' '.join('%x' % v for v in V))
