"""Checks for the L-pcx-189 note.  Usage: python check_bound31.py handback51.txt z51.txt [more proofs]

1. Parse a text proof (NN  rule  premises  line), recompute R = sum over lines of (uses - 1) and
   check L = 2A - 1 + R + U  (A axiom lines, U unary steps).
2. For the first file: lines 1..31; the PHP(4,3) axioms not among them; check over all 2^12 assignments
   that (unused axioms) + any 6 of lines 1..31 is satisfiable, and that some 7 make it unsat.
"""
import functools, itertools, re, sys

P = 'ABCD'
VARS = [(p, h) for p in range(4) for h in range(3)]
VI = {v: i for i, v in enumerate(VARS)}
N = 1 << 12


def parse_lit(s):
    s = s.strip()
    neg = s.startswith('¬')
    s = s.lstrip('¬')
    return (VI[(P.index(s[0]), int(s[1]))], not neg)


def parse_line(s):
    s = s.strip()
    if s == '∅':
        return frozenset()
    return frozenset(frozenset(parse_lit(x) for x in t.split('&')) for t in s.split('∨'))


def parse_proof(txt):
    out = []
    for raw in txt.splitlines():
        m = re.match(r'^\s*(\d+)\s+(axiom|and-intro|cut|weaken|and-elim)\s*([\d,]*)\s+(.*)$', raw)
        if not m:
            continue
        num, rule, prem, line = m.groups()
        prem = [int(x) for x in prem.split(',') if x]
        out.append((int(num), rule, prem, parse_line(line)))
    assert [o[0] for o in out] == list(range(1, len(out) + 1)), 'numbering'
    return out


def mask(line):
    """bitmask over 4096 assignments where the Res(2) line is true"""
    m = 0
    for a in range(N):
        for t in line:
            if all(((a >> v) & 1) == int(s) for v, s in t):
                m |= 1 << a
                break
    return m


def php_axioms():
    ax = []
    for p in range(4):
        ax.append(frozenset(frozenset([(VI[(p, h)], True)]) for h in range(3)))
    for h in range(3):
        for p, q in itertools.combinations(range(4), 2):
            ax.append(frozenset([frozenset([(VI[(p, h)], False)]), frozenset([(VI[(q, h)], False)])]))
    return ax


def counting(proof, name):
    uses = {}
    A = U = 0
    for num, rule, prem, line in proof:
        if rule == 'axiom':
            A += 1
        elif len(prem) == 1:
            U += 1
        for q in prem:
            assert q < num
            uses[q] = uses.get(q, 0) + 1
    L = len(proof)
    unused = [n for n, *_ in proof[:-1] if n not in uses]
    R = sum(u - 1 for u in uses.values())
    twice = sorted(n for n, u in uses.items() if u > 1)
    print(f'{name}: L={L} A={A} U={U} R={R} unused-nonfinal={unused} identity 2A-1+R+U={2*A-1+R+U}')
    print('   lines used more than once:', [(n, uses[n]) for n in twice])
    return proof


def semantic_sound(proof, name):
    ms = {num: mask(line) for num, _, _, line in proof}
    full = (1 << N) - 1
    ok = True
    for num, rule, prem, line in proof:
        if prem:
            need = full
            for q in prem:
                need &= ms[q]
            if need & ~ms[num]:
                ok = False
                print('  not entailed:', num)
    print(f'{name}: each line entailed by its premises: {ok}; final empty: {proof[-1][3] == frozenset()}')
    return ms


def main():
    hb = parse_proof(open(sys.argv[1], encoding="utf-8").read())
    counting(hb, 'handback51')
    ms = semantic_sound(hb, 'handback51')
    axs = php_axioms()
    axset = set(axs)
    for num, rule, prem, line in hb:
        if rule == 'axiom':
            assert line in axset, num
    for fn in sys.argv[2:]:
        zp = parse_proof(open(fn, encoding='utf-8').read())
        for num, rule, prem, line in zp:
            if rule == 'axiom':
                assert line in axset, (fn, num)
        counting(zp, fn)
        semantic_sound(zp, fn)
    first = hb[:31]
    lines31 = [line for _, _, _, line in first]
    assert len(set(lines31)) == 31, 'lines 1-31 not distinct'
    print('line 31 =', first[-1][3] and sorted(first[-1][3]))
    inside_ax = [line for _, rule, _, line in first if rule == 'axiom']
    unused = [a for a in axs if a not in set(lines31)]
    print(f'lines 1-31: {len(inside_ax)} axioms, {31-len(inside_ax)} inferences; unused axioms: {len(unused)}')
    M = (1 << N) - 1
    for a in unused:
        M &= mask(a)
    m31 = [ms[i] & M for i in range(1, 32)]
    print('unused axioms alone satisfiable:', M != 0)
    bad6 = 0
    for S in itertools.combinations(range(31), 6):
        x = M
        for i in S:
            x &= m31[i]
            if not x:
                break
        if not x:
            bad6 += 1
    print('6-subsets of lines 1-31 that with the unused axioms are UNSAT:', bad6, 'of', 736281)
    unsat7 = None
    for S in itertools.combinations(range(31), 7):
        x = M
        for i in S:
            x &= m31[i]
            if not x:
                break
        if not x:
            unsat7 = [i + 1 for i in S]
            break
    print('an UNSAT 7-subset (so the bound is exactly 31+7+13=51):', unsat7)
    # sanity: all 22 axioms unsat, any 21 sat
    allm = (1 << N) - 1
    for a in axs:
        allm &= mask(a)
    print('PHP(4,3) unsat:', allm == 0)
    mins = all((lambda mm: mm != 0)(
        __import__('functools').reduce(lambda u, v: u & v, [mask(b) for b in axs if b != a], (1 << N) - 1))
        for a in axs)
    print('every 21 of 22 axioms satisfiable (minimally unsat):', mins)


main()
