# Search model and pruning rules (written before the production runs)

Notation. n inputs x_0..x_{n-1}. P_n = the 1 + n + C(n,2) points of weight <= 2. A wire is
identified with its 0/1 vector on the n + C(n,2) nonzero points of P_n (every wire is 0 at
the zero point, since there are no constants). Layout: pair {i<j} -> bit j(j-1)/2+i,
singleton i -> bit C(n,2)+i; vectors are compared as unsigned integers. Target
T = all pair bits set, no singleton bits. Input x_i = singleton i plus all pairs containing i.
AND/OR of wires = bitwise AND/OR of vectors.

**Vector model (th2_extend).** A monotone circuit computes T_2^n iff its output vector equals
T: "only if" is trivial; "if" is th2_extend (proof: weight 0 gives 0 without constants;
weight 1, 2 by assumption; weight >= 3 dominates a pair, so the output is >= 1 there).
Consequently, any transformation that keeps the output vector equal to T keeps correctness,
even if it changes the function computed on points of weight >= 3. All rules below are
statements about the vector model.

**Collapse.** For Z a set of inputs, the restriction of a vector to the points avoiding Z
is w_Z. A gate *collapses under Z* if w_Z = 0 or w_Z = u_Z for an earlier wire u (input or
gate). The non-collapsed gates form a T_2^{n-|Z|} circuit on the inputs outside Z (each
non-collapsed gate op(a,b) has a_Z, b_Z equal to 0 or to non-collapsed wires; 0 or equal
operands would make it collapse), so #collapsed_Z <= s - M(n-|Z|) whenever n-|Z| >= 2
(the restricted target is then nonzero, so the output is represented). The number of
collapsed gates under Z equals |gates| - #(distinct values of g_Z not in {0} U {inputs_Z}),
so it does not depend on the gate order.

**Minimal normal form.** We refute circuits of exactly s gates where s <= M(n) is already
known (M(n) >= M(n-1)+2, see below), or enumerate circuits with s = M(n) gates. In both
cases the circuit may be taken *minimum* (no circuit with fewer gates exists), which gives:

- **R1 (distinct, nonzero).** No gate vector is 0, equal to an input, or equal to another
  wire. Otherwise replace that gate by the constant false / the equal wire and propagate
  (AND(0,y)=0, OR(0,y)=y): the output vector is unchanged and the circuit gets smaller.
  Also each gate has two distinct operands (op(a,a)=a).
- **R2 (canonical topological order).** Gates have distinct vectors, so every DAG has a
  unique lexicographically smallest topological order (the greedy order: always place the
  smallest available vector). In it, if gate k reads only wires before position j (j<k),
  then vec(j) < vec(k). The search requires: new gate vector > max vector of all gates
  placed after its later operand. (A necessary condition of the greedy order.)
- **R3 (everything used).** Every non-output gate is read by a later gate (else delete it)
  and every input is read (T_2^n depends on every input). The output is the unique sink,
  hence the last gate of any topological order. With U = #wires not yet read (inputs and
  gates), each new gate lowers U by at most 1 and the final U is 1, so U-1 <= #gates left.
- **R4 (output last).** The target vector appears exactly once, as the last gate.
- **R5 (gate elimination).** For every Z with 1 <= |Z| <= n-2, #collapsed_Z(prefix) <=
  s - M(n-|Z|) (collapse is decided by the prefix, and the count only grows). The collapse
  test is exact: Z is counted iff w_Z = 0 or w_Z = u_Z for some earlier wire u, computed as
  "Z covers the point set of w xor u". M values are those established earlier in the
  bootstrap (M(2)=1 by hand, M(3), M(4) by this program, M(5..7) given and reproduced).
- **R6 (future collapses).** Every unread wire of a prefix is read later (R3). If its
  restriction under Z is 0, its reader op(w,y) has value 0 or y_Z under Z, i.e. collapses.
  One gate reads at most two such wires, so at least ceil(u0_Z/2) future gates collapse
  under Z (u0_Z = #unread wires with zero restriction). Prune if count_Z + ceil(u0_Z/2)
  exceeds the R5 bound.
- **R7 (input symmetry, direct mode only).** Choose the input labelling pi minimising the
  greedy sequence seq(pi(C)) lexicographically. For a prefix P (length k) of the greedy
  order of such a canonical C and any permutation pi: P <=lex greedy(pi(P)), because
  P <= seq(pi(C))[1..k] (minimality of the labelling) and seq(pi(C))[1..k] <= greedy(pi(P))
  (greedy(pi(P)) followed by the rest is a topological order of pi(C), pi(P) being
  downward closed, and seq is the lex-min one). Checked for all pi in S_n at depths <= D.
  Not used with S_n in lift mode (there the labelling is fixed by the decomposition; see
  R7L for the subgroup that remains).

**At least two collapses for some input (deletion step).** Let g1 = op(x_a, x_b) be the first
gate. If op = AND: if x_a has >= 2 readers they all collapse under {a}; if g1 is its only
reader, g1 -> 0 under {a}, g1 is not the output (n >= 3), and its reader collapses. If
op = OR and both x_a, x_b were read only by g1, the output would depend on (x_a, x_b) only
via x_a OR x_b, but T(e_a+e_b) = 1 != 0 = T(e_a); so one of them has >= 2 readers. Hence
some input has >= 2 collapses and M(n) >= M(n-1) + 2.

## Decomposition used for n = 8 (single-input zeroing, not pair restrictions)

For a hypothetical 18-gate T_2^8 circuit: every input has <= 18 - M(7) = 2 collapses (R5)
and some input has >= 2, so some input has exactly 2. Relabel it x_7. The 16 non-collapsed
gates restrict to a 16-gate (= optimal) T_2^7 circuit on x_0..x_6, whose value set V is in
OPT(7) (list of S_7-classes of value sets of 16-gate T_2^7 circuits). Relabel x_0..x_6 so
that V is the stored class representative.

- **L1 (lift filter).** Lift mode searches n-input circuits with R1-R6 where each new gate's
  restriction r under x_{n-1}=0 is either an unused element of V (non-collapsed) or one of
  {0, restricted inputs, used elements of V} (collapsed; at most c of these). The
  restrictions of earlier wires are exactly {0} U inputs U (used part of V), so this is the
  exact collapse test for Z = {n-1}. At the end all of V is used and exactly c gates
  collapsed.

## Enumeration of OPT(n) (needed: OPT(7)), recursive, with cross-checks

For a 16-gate T_2^7 circuit every input has <= 16 - 13 = 3 collapses.
- **Case A:** some input has exactly 3: its 13 non-collapsed gates are an optimal T_2^6 value
  set, so the circuit is found by `lift -c 3` from OPT(6).
- **Case B:** every input has <= 2: found by a direct search with R5's |Z|=1 bound capped at 2
  (`-cap1 2`), which is exactly the case condition (exact collapse counts).
OPT(7) = canon(LiftA) U canon(CaseB). The same scheme gives OPT(5), OPT(6) from OPT(4), OPT(5),
and for n = 5, 6 it is cross-checked against a full direct enumeration.

## Additional rules added after the first measurements (justified before production use)

- **R9 (lookahead; consequence of R1, R3, R4).** With two gates left the remaining gates are
  g = op(a,b) and the target T = op(g,c) (the last gate must read g, which would otherwise
  be unread); every currently unread wire must be among {a,b,c}. With one gate left after
  placing w, T = op(w,c) and it must read every unread wire. With three gates left, some
  g1 = op(a,b) must admit the two-gate completion above (this covers the three possible
  shapes T=op(g1,op(c,d)), T=op(op(g1,c),d), T=op(g1,op(g1,c))). Only necessary conditions
  are tested (e.g. g is only required to differ from 0, T, a, b), so pruning is sound.
  Option `-la` (two and one gate left) is used in production; `-la3` was measured only.
- **R7' (untouched inputs, consequence of R7).** If the new gate reads inputs that no
  earlier gate reads, they must be the smallest such indices. Proof: for untouched u < v,
  the transposition (u v) fixes every earlier gate vector (those gates do not depend on
  x_u, x_v) and maps the new gate to a strictly smaller vector (its top differing bit is the
  singleton or pair bit of v), so greedy(tau(P)) <lex P, which R7 forbids. Measured to give
  almost nothing over R7 at depth 5; not used in production.

- **R7L (lift symmetry).** In a t-variable lift the zeroed inputs x_{n-t..n-1} are
  interchangeable: permuting them changes neither the restriction (which only sees the
  points avoiding them) nor any cap (caps depend on |Z| only). So the set of circuits the
  lift must find is closed under G = Sym({n-t..n-1}), and the R7 argument with G in place
  of S_n applies: prefixes must satisfy P <=lex greedy(pi(P)) for all pi in G (`-D` in lift
  mode; checked at all depths). Validated at n = 6: same 47 B1 classes, half the nodes;
  3-variable lift UNSAT with 5.7x fewer nodes.

## Case B at n = 7 is split further (pair/triple cascade)

Case B = 16-gate T_2^7 circuits with every single collapse count <= 2. A direct case-B search
was measured to be too slow (> 30 worker-hours). It is split by exact collapse counts,
using that c_Z = s - M(n-|Z|) means the non-collapsed gates under Z form an *optimal*
T_2^{n-|Z|} circuit, whose value set is then in OPT(n-|Z|):
- **B1:** some pair Z has c_Z = 16 - M(5) = 6. Relabel Z = {5,6} and the restriction to the
  canonical OPT(5) representative: `lift -t 2 -c 6` from OPT(5) with the case-B cap
  `-cap1 2` (L1 generalised: the restriction zeroes the last t variables).
- **B2a:** all pairs <= 5 and some triple has c_Z = 16 - M(4) = 9: `lift -t 3 -c 9` from
  OPT(4) with caps 1:2, 2:5.
- **B2b:** all singles <= 2, pairs <= 5, triples <= 8: direct search with these caps.
Every case-B circuit falls in B1, B2a or B2b. The same cascade at n = 6 (B1 from OPT(4),
residual with caps 2/5) reproduces exactly the 51 case-B classes found directly.
Caps only shrink the R5 bounds; R5/R6 stay sound because a capped circuit satisfies them.

Implemented but not used for any reported result: `-ru` (a restricted-usage bound; it lost
classes when combined with caps until fixed, then gave no speed-up), `-noand` (no AND of two
inputs when all single bounds are <= 2; negligible effect), `-la3`, `-symu`.

## Canonical forms
canon: min over the permutations that respect a refined vertex-invariant order of the sorted
image list (an orbit invariant since the allowed set transforms covariantly); checked
against the brute-force min over all n! permutations (`checksets`).
