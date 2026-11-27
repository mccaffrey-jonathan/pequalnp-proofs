"""Single-call solve: solve.py n s [solver] [flags...]
flags: noadj noinp nodist ladder nomono
"""
import sys, time, ctypes, json
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass
from pysat.solvers import Solver
from th2enc import Enc, check_th2

n, s = int(sys.argv[1]), int(sys.argv[2])
solver = sys.argv[3] if len(sys.argv) > 3 else 'cadical195'
flags = set(sys.argv[4:])
t0 = time.time()
E = Enc(n, s, sym_adj='noadj' not in flags, sym_inp='noinp' not in flags,
        distinct='nodist' not in flags, card='ladder' if 'ladder' in flags else 'seqcounter',
        mono_redundant='nomono' not in flags,
        restrict_levels=max([int(f[1:]) for f in flags if f[0]=='R'] or [0]))
tb = time.time() - t0
with Solver(name=solver, bootstrap_with=E.cl) as S:
    r = S.solve()
    dt = time.time() - t0
    line = f'n={n} s={s} solver={solver} flags={sorted(flags)} vars={E.pool.top} clauses={len(E.cl)} ' \
           f'result={"SAT" if r else "UNSAT"} build={tb:.1f}s total={dt:.1f}s'
    print(line, flush=True)
    if r:
        g = E.decode(S.get_model())
        print('gates', json.dumps(g), 'verified_all_inputs', check_th2(n, g), flush=True)
