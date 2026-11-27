"""Soundness check of symmetry breaking: canonical forms of all solutions found by two DFS
versions must give the same set of isomorphism classes (input permutation x topological order).
usage: canon_check.py n fileA fileB   (files: lines 'circuit [...]')"""
import sys, json, itertools

def load(fn):
    out = []
    for line in open(fn):
        if line.startswith('circuit '):
            out.append(json.loads(line[8:]))
    return out

def canon(n, gates):
    s = len(gates)
    best = None
    for sig in itertools.permutations(range(n)):
        # gate nodes: original index k (wire n+k); operands: inputs relabelled by sig, gates by node id
        ops = []
        for op, (a, b) in gates:
            ops.append((op, a, b))
        placed = {}  # node k -> new wire index
        seq = []
        remaining = set(range(s))
        while remaining:
            cands = []
            for k in remaining:
                op, a, b = ops[k]
                def m(x):
                    if x < n:
                        return sig[x]
                    return placed.get(x - n)
                ma, mb = m(a), m(b)
                if ma is None or mb is None:
                    continue
                x, y = sorted((ma, mb))
                cands.append(((x, y, 0 if op == 'and' else 1), k))
            key, k = min(cands)
            placed[k] = n + len(seq)
            seq.append(key)
            remaining.remove(k)
        seq = tuple(seq)
        if best is None or seq < best:
            best = seq
    return best

n = int(sys.argv[1])
A = load(sys.argv[2]); B = load(sys.argv[3])
cA = set(canon(n, g) for g in A); cB = set(canon(n, g) for g in B)
print(f'{sys.argv[2]}: {len(A)} solutions, {len(cA)} classes; {sys.argv[3]}: {len(B)} solutions, {len(cB)} classes; equal={cA == cB}')
print('only in A:', len(cA - cB), 'only in B:', len(cB - cA))
