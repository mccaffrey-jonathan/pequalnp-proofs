# enc6.py = enc5.py with solver names cadical195 / cadical300 added (benchmark Sun 04:45); nothing else changed.
# enc5.py = enc4.py with symmetry (Sun 01:50): --symcube=A,B fixes gate 0 = OR(A, B) for a representative of the
# orbit of the pair {A, B} under the 24 permutations of the 4 bits (they map core inputs to core inputs and the
# target set to itself). Argument: take a minimum core circuit; some gate reads two inputs (the first one). Permute
# the bits so that its pair becomes the representative; the circuit stays a minimum core circuit. Move that gate
# to position 0 (it reads only inputs), then order the rest greedily (lex-smallest available gate first). The
# greedy order satisfies the lex rule for every consecutive pair except possibly gates 0 and 1, so that one lex
# constraint is DROPPED (--symcube only). --g1=C,D also fixes gate 1 = OR(wire C, wire D), C < D <= N (gate 1 cannot
# be an AND: an AND reads two gates and only gate 0 exists), to split each orbit cube into sub-cubes.
# The 7 orbit representatives on the 11 core inputs: (0,1) (0,3) (0,7) (0,8) (0,10) (3,6) (3,10).
# enc4.py = enc3.py plus (Sat 22:45): ALWAYS forbid an AND gate reading an input (on one-hot rows it is a copy of
# that input or empty, so a minimum circuit has none), and --cube A,B fixes gate 0 = OR(input A, input B) (core
# indices 0..N-1). Gate 0 reads two inputs (it is first) and is not AND (AND of two inputs is empty), so the 55
# cubes A<B cover every circuit: all cubes UNSAT at G <=> G UNSAT.
# enc2.py G SOLVER [--plain] : exact synthesis for L-meta-19061 at EXACTLY G gates, with constraints that every
# MINIMUM circuit can be brought to satisfy (so: some G <= 21 SAT  <=>  a circuit with <= 21 gates exists).
# Model: on the one-hot input e_p every wire is 0/1; a wire is the set of p where it is 1. OR = union, AND =
# intersection. Input 0 is in no output; replacing it by the empty set keeps every output and makes each gate
# that reads it redundant, so a minimum circuit never reads input 0. We use inputs 1..15 (wire k-1 = input k)
# and rows p = 1..15; the Lean wire index of input k is k, of gate g is 16 + g (input 0 = wire 0 unused).
# Constraints valid for a minimum circuit (unless --plain):
#  - every gate is read by a later gate or is an output (else delete it);
#  - no two wires are equal, no gate wire is empty or the full set {1..15} (else redirect and delete);
#  - greedy topological order: if gate g does not read gate g-1, then (a,b) of gate g-1 <=lex (a,b) of gate g.
# Prints: SAT G=.. gates=<json, Lean indices> outs=<json, Lean indices>  |  UNSAT G=..
import sys, json, time
# needs python-sat (pip install python-sat)
from pysat.solvers import Glucose4, Cadical153, Cadical195, Cadical300
from pysat.card import CardEnc

G = int(sys.argv[1]); SOLV = {"cadical": Cadical153, "cadical195": Cadical195, "cadical300": Cadical300, "glucose": Glucose4}[sys.argv[2]]
plain = "--plain" in sys.argv
ELEMS = [p for p in range(1, 16) if bin(p).count("1") >= 2] if "--core" in sys.argv else list(range(1, 16))
N = len(ELEMS); R = ELEMS; T = len(R); NB = 4; W = N + G
if "--core" in sys.argv: R = [p for p in ELEMS]
top = [0]
def nv():
    top[0] += 1; return top[0]
cl = []
def exactly_one(lits):
    cl.append(list(lits))
    enc = CardEnc.atmost(list(lits), 1, top_id=top[0], encoding=1); top[0] = max(top[0], enc.nv); cl.extend(enc.clauses)
val = {(w, t): nv() for w in range(W) for t in range(T)}
for t in range(T):
    for k in range(N):
        cl.append([val[k, t] if k == t else -val[k, t]])
L = {}; Rr = {}; isand = {}
for g in range(G):
    w = N + g
    for a in range(w): L[g, a] = nv()
    for b in range(w): Rr[g, b] = nv()
    isand[g] = nv()
    exactly_one([L[g, a] for a in range(w)]); exactly_one([Rr[g, b] for b in range(w)])
    for a in range(w):           # a < b
        for b in range(a + 1):
            cl.append([-L[g, a], -Rr[g, b]])
    for t in range(T):
        x = nv(); y = nv()       # values of the left and right inputs on row t
        for a in range(w):
            cl += [[-L[g, a], -val[a, t], x], [-L[g, a], val[a, t], -x]]
            cl += [[-Rr[g, a], -val[a, t], y], [-Rr[g, a], val[a, t], -y]]
        z = val[w, t]; s = isand[g]
        cl += [[-s, -z, x], [-s, -z, y], [-s, z, -x, -y]]       # and
        cl += [[s, z, -x], [s, z, -y], [s, -z, x, y]]           # or
outsel = {}
for v in range(NB):
    for w in range(N, W):
        outsel[v, w] = nv()
        for t in range(T):
            want = bool((R[t] >> v) & 1)
            cl.append([-outsel[v, w], val[w, t] if want else -val[w, t]])
    exactly_one([outsel[v, w] for w in range(N, W)])
if not plain:
    for g in range(G):
        w = N + g
        readers = [L[h, w] for h in range(g + 1, G)] + [Rr[h, w] for h in range(g + 1, G)]
        cl.append(readers + [outsel[v, w] for v in range(NB)])
        cl.append([val[w, t] for t in range(T)])                  # nonempty
        cl.append([-val[w, t] for t in range(T)])                 # not full
        for u in range(w):                                         # distinct from every earlier wire
            ds = []
            for t in range(T):
                d = nv(); ds.append(d)
                cl += [[-d, val[w, t], val[u, t]], [-d, -val[w, t], -val[u, t]]]
            cl.append(ds)
    # lex order of consecutive independent gates: with A_g = a, B_g = b,
    # if gate g does not read wire N+g-1: A_{g-1} <= A_g, and A_{g-1} = A_g -> B_{g-1} <= B_g
    for g in range(2 if any(x.startswith('--symcube=') for x in sys.argv) else 1, G):
        p = N + g - 1; dep = [L[g, p], Rr[g, p]]       # gate g reads gate g-1 (only possible as b, but keep both)
        for a in range(N + g - 1):
            for a2 in range(a + 1, N + g - 1):         # A_{g-1} = a2 > A_g = a forbidden unless dep
                cl.append(dep + [-L[g - 1, a2], -L[g, a]])
            for b in range(N + g - 1):
                for b2 in range(b + 1, N + g - 1):     # same a, B_{g-1} = b2 > B_g = b forbidden unless dep
                    cl.append(dep + [-L[g - 1, a], -L[g, a], -Rr[g - 1, b2], -Rr[g, b]])
if "--oronly" in sys.argv:  # OR gates only; every gate lies in the cone of an output, so its set is inside one
    for g in range(G):
        cl.append([-isand[g]])
        w = N + g; sub = []
        for v in range(NB):
            s = nv(); sub.append(s)
            for t in range(T):
                if not (R[t] >> v) & 1: cl.append([-s, -val[w, t]])
        cl.append(sub)
if "--needand" in sys.argv:  # OR-only needs 22 on 16 inputs (NOTES.md), so a 17-gate core has an AND gate;
    cl.append([isand[g] for g in range(G)])
    for g in range(G):           # an AND gate reads two gates (AND with an input is a copy of it or empty)
        for a in range(N):
            cl.append([-isand[g], -L[g, a]]); cl.append([-isand[g], -Rr[g, a]])
for g in range(G):               # (enc4) an AND gate reads two gates
    for a in range(N):
        cl.append([-isand[g], -L[g, a]]); cl.append([-isand[g], -Rr[g, a]])
SYM = next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--symcube=")), None)
G1 = next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--g1=")), None)
assert not (SYM and any(x.startswith("--cube=") for x in sys.argv)), "--symcube and --cube are exclusive"
if SYM:
    sa, sb = (int(u) for u in SYM.split(",")); assert (sa, sb) in {(0,1),(0,3),(0,7),(0,8),(0,10),(3,6),(3,10)}
    cl.append([L[0, sa]]); cl.append([Rr[0, sb]]); cl.append([-isand[0]])
if G1:
    assert SYM and G >= 2
    ga, gb = (int(u) for u in G1.split(",")); cl.append([L[1, ga]]); cl.append([Rr[1, gb]]); cl.append([-isand[1]])
CUBE = next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--cube=")), None)
if CUBE:
    ca, cb = (int(u) for u in CUBE.split(","))
    cl.append([L[0, ca]]); cl.append([Rr[0, cb]]); cl.append([-isand[0]])
if SYM: CUBE = f"sym{SYM}" + (f"/g1={G1}" if G1 else "")
t0 = time.time()
with SOLV(bootstrap_with=cl) as s:
    ok = s.solve()
    m = set(l for l in s.get_model() if l > 0) if ok else None
dt = time.time() - t0
if not ok:
    print(f"UNSAT G={G} cube={CUBE} solver={sys.argv[2]} plain={plain} vars={top[0]} clauses={len(cl)} time={dt:.1f}s", flush=True); sys.exit(1)
lean = lambda w: ELEMS[w] if w < N else 16 + (w - N)   # our wire -> Lean wire index
gates = []
for g in range(G):
    a = next(x for x in range(N + g) if L[g, x] in m); b = next(x for x in range(N + g) if Rr[g, x] in m)
    gates.append(("and" if isand[g] in m else "or", [lean(a), lean(b)]))
outs = [lean(next(w for w in range(N, W) if outsel[v, w] in m)) for v in range(NB)]
if "--core" in sys.argv:  # full circuit: OR the weight-1 input 2^v onto core output v (4 more gates)
    print(f"CORE-SAT G={G} gates={json.dumps(gates)} outs={json.dumps(outs)}", flush=True)
    for v in range(NB):
        gates.append(("or", [outs[v], 1 << v])); outs[v] = 16 + len(gates) - 1
# independent re-evaluation with the Lean semantics on all 16 one-hot inputs (input 0 included)
for p in range(16):
    wv = [k == p for k in range(16)]
    for op, ins in gates:
        xs = [wv[i] if i < len(wv) else False for i in ins]
        wv.append(all(xs) if op == "and" else any(xs))
    for v in range(NB):
        assert wv[outs[v]] == bool((p >> v) & 1), (p, v)
print(f"SAT G={G} cube={CUBE} solver={sys.argv[2]} time={dt:.1f}s gates={json.dumps(gates)} outs={json.dumps(outs)}", flush=True)
