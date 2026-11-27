"""Direct evaluation of gate lists on all 2^n inputs (independent of the search code).

Gate list format: [["and"|"or", [a, b]], ...]; wires 0..n-1 are inputs, wire n+k is gate k;
output = last gate.  Checks: fan-in 2, AND/OR only (Monotone2), operands earlier wires, and
output == [at least 2 of the n inputs are 1] on every input.
usage: verify_circuits.py n  < file with one JSON gate list per line  (or no stdin: built-ins)
"""
import sys, json, itertools


def check(n, gates):
    for k, (op, ab) in enumerate(gates):
        if op not in ('and', 'or') or len(ab) != 2 or not all(0 <= x < n + k for x in ab):
            return False, f'bad gate {k}: {op} {ab}'
    for bits in range(1 << n):
        w = [bool(bits >> j & 1) for j in range(n)]
        for op, (a, b) in gates:
            w.append((w[a] and w[b]) if op == 'and' else (w[a] or w[b]))
        if w[-1] != (bin(bits).count('1') >= 2):
            return False, f'wrong at input {bits:0{n}b}'
    return True, f'ok: {len(gates)} gates, monotone2, computes T_2^{n} on all {1 << n} inputs'


def chain(n):
    g, s, t = [], 0, None
    for k in range(1, n):
        g.append(['and', [s, k]]); a = n + len(g) - 1
        if t is None:
            t = a
        else:
            g.append(['or', [t, a]]); t = n + len(g) - 1
        if k < n - 1:
            g.append(['or', [s, k]]); s = n + len(g) - 1
    return g


def grid(rows, n):
    """T_2 = T_2(row ORs) | T_2(column ORs) with chains; rows: list of lists of inputs."""
    g = []
    def OR(a, b):
        g.append(['or', [a, b]]); return n + len(g) - 1
    def AND(a, b):
        g.append(['and', [a, b]]); return n + len(g) - 1
    def orall(xs):
        x = xs[0]
        for y in xs[1:]:
            x = OR(x, y)
        return x
    def t2(xs):
        s, t = xs[0], None
        for k in range(1, len(xs)):
            a = AND(s, xs[k])
            t = a if t is None else OR(t, a)
            if k < len(xs) - 1:
                s = OR(s, xs[k])
        return t
    ncol = max(len(r) for r in rows)
    cols = [[r[c] for r in rows if c < len(r)] for c in range(ncol)]
    R = [orall(r) for r in rows]
    Cc = [orall(c) for c in cols]
    tr, tc = t2(R), t2(Cc)
    OR(tr, tc)
    return g


if __name__ == '__main__':
    n = int(sys.argv[1])
    if sys.stdin.isatty() or len(sys.argv) > 2:
        print('chain', n, check(n, chain(n)))
        if n == 9:
            print('3x3 grid', check(9, grid([[0, 1, 2], [3, 4, 5], [6, 7, 8]], 9)))
        if n == 8:
            print('2x4 grid', check(8, grid([[0, 1, 2, 3], [4, 5, 6, 7]], 8)))
            print('3+3+2 grid', check(8, grid([[0, 1, 2], [3, 4, 5], [6, 7]], 8)))
    else:
        for line in sys.stdin:
            line = line.strip()
            if not line:
                continue
            if line.startswith('circuit '):
                line = line[len('circuit '):]
            g = json.loads(line)
            print(check(n, g)[1], json.dumps(g))
