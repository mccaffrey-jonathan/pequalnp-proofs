# anneal.py G SECONDS SEED : simulated annealing for a G-gate AND/OR set circuit on the 11-element core
# (one-hot inputs p in 3,5,6,7,9,10,11,12,13,14,15; wire = set of p where it is 1; OR = union, AND = intersection).
# Cost = sum over the 4 targets of min over wires of |wire xor target|. Cost 0 = a core circuit; the full
# 16-input circuit adds 4 OR gates (target v gets input 2^v). Prints FOUND <json> or BEST <cost>.
import sys, random, time, json
G, SECS, SEED = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
rnd = random.Random(SEED)
E = [p for p in range(1, 16) if bin(p).count("1") >= 2]; N = len(E)
TG = [sum(1 << i for i, p in enumerate(E) if (p >> v) & 1) for v in range(4)]
pc = [bin(x).count("1") for x in range(1 << N)]
def evaluate(gs):
    w = [1 << i for i in range(N)]
    for op, a, b in gs:
        w.append(w[a] & w[b] if op else w[a] | w[b])
    return w
def cost(gs):
    w = evaluate(gs)[N:]
    return sum(min(pc[x ^ t] for x in w) for t in TG)
def rand_gate(g):
    a = rnd.randrange(N + g); b = rnd.randrange(N + g - 1)
    if b >= a: b += 1
    return (1 if rnd.random() < 0.25 else 0, min(a, b), max(a, b))
def init():
    return [rand_gate(g) for g in range(G)]
t_end = time.time() + SECS; best = None; restarts = 0
while time.time() < t_end:
    gs = init(); c = cost(gs); T = 2.0; restarts += 1
    for it in range(200000):
        g = rnd.randrange(G); old = gs[g]
        r = rnd.random()
        if r < 0.15: new = (1 - old[0], old[1], old[2])
        else: new = rand_gate(g)
        gs[g] = new; c2 = cost(gs)
        if c2 <= c or rnd.random() < pow(2.718, (c - c2) / T): c = c2
        else: gs[g] = old
        T = max(0.05, T * 0.99997)
        if best is None or c < best: best = c
        if c == 0:
            w = evaluate(gs)
            outs = [w.index(t, N) for t in TG]
            print("FOUND", json.dumps({"elems": E, "gates": gs, "outs": outs}), flush=True); sys.exit(0)
        if time.time() > t_end: break
print(f"BEST {best} restarts={restarts}", flush=True)
