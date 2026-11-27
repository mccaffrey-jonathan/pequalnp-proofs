"""Audit: generate T_2^n circuits of size 3n-5 from binary trees (independent of the betT search).
At an internal node with children A, B (each giving OR_X and, for non-leaves, T2_X):
  OR = OR_A | OR_B (omitted at the root)
  T2 variants: both leaves: and(x, y)
               leaf x + internal B: or(T2_B, and(x, OR_B))  |  and(or(T2_B, x), OR_B)
               both internal: or(or(T2_A,T2_B), and(OR_A,OR_B)) | or(or(T2_A, and), T2_B)
                              | or(T2_A, or(T2_B, and)) | and(or(T2_A, OR_B), or(T2_B, OR_A))
Every node costs [non-root] + 1 + #internal children, so every tree gives 3n - 5 gates.
usage: gen_tree.py n [extra]  -> JSON gate lists on stdout (output = last gate)"""
import sys, itertools, json

n = int(sys.argv[1])

def shapes(k):
    """unordered binary tree shapes with k leaves, as nested tuples; leaf = None"""
    if k == 1:
        return [None]
    out = []
    for a in range(1, k // 2 + 1):
        b = k - a
        SA, SB = shapes(a), shapes(b)
        for i, x in enumerate(SA):
            for j, y in enumerate(SB):
                if a == b and j < i:
                    continue
                out.append((x, y))
    return out

def nleaves(t):
    return 1 if t is None else nleaves(t[0]) + nleaves(t[1])

def build(t, choice_iter):
    """returns list of circuits (gate lists); enumerates all variant choices"""
    res = []
    def rec(t, gates, nextleaf, root, k):
        # k(gates, nextleaf, (or_wire, t2_wire)) continuation
        if t is None:
            return k(gates, nextleaf + 1, (nextleaf, None))
        A, B = t
        def afterA(g1, nl1, ra):
            def afterB(g2, nl2, rb):
                outs = []
                orA, tA = ra; orB, tB = rb
                def emit(gl, op, a, b):
                    gl = gl + [[op, [a, b]]]
                    return gl, n + len(gl) - 1
                variants = []
                if tA is None and tB is None:
                    def v(gl):
                        gl, t2 = emit(gl, 'and', orA, orB); return gl, t2
                    variants = [v]
                elif tA is None or tB is None:
                    x, oB, t2B = (orA, orB, tB) if tA is None else (orB, orA, tA)
                    def v1(gl):
                        gl, w = emit(gl, 'and', x, oB); gl, t2 = emit(gl, 'or', t2B, w); return gl, t2
                    def v2(gl):
                        gl, w = emit(gl, 'or', t2B, x); gl, t2 = emit(gl, 'and', w, oB); return gl, t2
                    variants = [v1, v2]
                else:
                    def v1(gl):
                        gl, w = emit(gl, 'or', tA, tB); gl, c = emit(gl, 'and', orA, orB); gl, t2 = emit(gl, 'or', w, c); return gl, t2
                    def v2(gl):
                        gl, c = emit(gl, 'and', orA, orB); gl, w = emit(gl, 'or', tA, c); gl, t2 = emit(gl, 'or', w, tB); return gl, t2
                    def v3(gl):
                        gl, c = emit(gl, 'and', orA, orB); gl, w = emit(gl, 'or', tB, c); gl, t2 = emit(gl, 'or', tA, w); return gl, t2
                    def v4(gl):
                        gl, p = emit(gl, 'or', tA, orB); gl, q = emit(gl, 'or', tB, orA); gl, t2 = emit(gl, 'and', p, q); return gl, t2
                    variants = [v1, v2, v3, v4]
                for v in variants:
                    gl, t2 = v(list(g2))
                    if root:
                        outs += k(gl, nl2, (None, t2))
                    else:
                        gl, orw = emit(gl, 'or', orA, orB)
                        outs += k(gl, nl2, (orw, t2))
                return outs
            return rec(B, g1, nl1, False, afterB)
        return rec(A, gates, nextleaf, False, afterA)
    return rec(t, [], 0, True, lambda gl, nl, r: [gl])

seen = set()
for t in shapes(n):
    for gl in build(t, None):
        key = json.dumps(gl)
        if key not in seen:
            seen.add(key)
            print(key)
