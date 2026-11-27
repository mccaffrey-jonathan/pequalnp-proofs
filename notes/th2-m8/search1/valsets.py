"""Extract gate-value sets (on the weight<=2 points of n variables) from DFS solution files.
Bit layout (same as the C++ search): bit j = e_j (j<n), then one bit per pair (a<b) in lex order.
usage: valsets.py n solfile outfile   -> one line per distinct value set: 's' then hex values"""
import sys, json, itertools
n = int(sys.argv[1])
pts = [(j,) for j in range(n)] + list(itertools.combinations(range(n), 2))
inp = []
for j in range(n):
    inp.append(sum(1 << k for k, p in enumerate(pts) if j in p))
seen = set(); out = []
cnt = 0
for line in open(sys.argv[2]):
    if not line.startswith('circuit '):
        continue
    g = json.loads(line[8:]); cnt += 1
    w = list(inp)
    for op, (a, b) in g:
        w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    vs = tuple(sorted(w[n:]))
    if vs not in seen:
        seen.add(vs); out.append(vs)
with open(sys.argv[3], 'w') as f:
    for vs in out:
        f.write(' '.join('%x' % v for v in vs) + '\n')
print(f'{cnt} circuits, {len(out)} distinct value sets')
