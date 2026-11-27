"""Independent re-check of printed circuits: evaluates every gate on all 2^n inputs.

usage: python verify_circuit.py N FILE
FILE contains lines like '  g3 = x2 AND g2   [...]' (the program's SOLUTION blocks).
Every SOLUTION block is checked; the last gate of a block is its output.
"""
import re
import sys


def check(n, gates):
    ok = True
    for x in range(1 << n):
        val = {f"x{i}": (x >> i) & 1 for i in range(n)}
        for name, a, op, b in gates:
            if op == "AND":
                val[name] = val[a] & val[b]
            elif op == "OR":
                val[name] = val[a] | val[b]
            else:
                raise ValueError(op)
        if val[gates[-1][0]] != (1 if bin(x).count("1") >= 2 else 0):
            ok = False
    return ok


def main():
    n = int(sys.argv[1])
    blocks, cur = [], None
    pat = re.compile(r"^\s*(g\d+) = (\w+) (AND|OR)\s+(\w+)")
    for line in open(sys.argv[2], encoding="utf-8"):
        if line.startswith("SOLUTION"):
            cur = []
            blocks.append(cur)
            continue
        m = pat.match(line)
        if m and cur is not None:
            cur.append((m.group(1), m.group(2), m.group(3), m.group(4)))
    good = 0
    for blk in blocks:
        names = [g[0] for g in blk]
        assert len(set(names)) == len(names)
        # operands must be inputs or earlier gates
        seen = {f"x{i}" for i in range(n)}
        for name, a, _, b in blk:
            assert a in seen and b in seen, (name, a, b)
            seen.add(name)
        r = check(n, blk)
        good += r
        print(f"circuit with {len(blk)} gates: {'computes T_2^%d on all %d inputs' % (n, 1 << n) if r else 'WRONG'}")
    print(f"{good}/{len(blocks)} circuits verified")


if __name__ == "__main__":
    main()
