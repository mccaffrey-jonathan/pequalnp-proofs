"""Enumerate all solutions (circuits in symmetry-broken form) for n, s: enum.py n s [flags] [maxsol]"""
import sys, time, ctypes, json
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass
from pysat.solvers import Solver
from th2enc import Enc, check_th2

n, s = int(sys.argv[1]), int(sys.argv[2])
flags = set(a for a in sys.argv[3:] if not a.isdigit())
maxsol = int([a for a in sys.argv[3:] if a.isdigit()][0]) if any(a.isdigit() for a in sys.argv[3:]) else 10**9
E = Enc(n, s, restrict_levels=max([int(f[1:]) for f in flags if f[0] == 'R'] or [0]))
t0 = time.time()
cnt = 0
out = open(f'logs/enum_n{n}_s{s}.jsonl', 'w')
with Solver(name='cadical195', bootstrap_with=E.cl) as S:
    while cnt < maxsol and S.solve():
        g = E.decode(S.get_model())
        assert check_th2(n, g)
        cnt += 1
        out.write(json.dumps(g) + '\n'); out.flush()
        block = []
        for i, (op, (a, b)) in enumerate(g):
            block.append(-E.sel[i, a, b])
            block.append(E.V('op', i) if op == 'and' else -E.V('op', i))
        S.add_clause(block)
        if cnt % 100 == 0:
            print(cnt, f'{time.time()-t0:.1f}s', flush=True)
print(f'n={n} s={s} flags={sorted(flags)} solutions={cnt} time={time.time()-t0:.1f}s', flush=True)
