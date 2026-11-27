# Bet T result: exact monotone circuit size of T_2^n at n = 8 (and 9)

(2026-11-27, search1/. About 2 h wall of the 6 h budget, at most 12 nice-19 workers in
WSL; total compute for n=8 about 6 core-hours.)

## One line

**M(8) = 19**. No monotone fan-in-2 AND/OR circuit with 18 gates computes
"at least 2 of 8". This rests on an exhaustive computer search, split into two cases. Every pruning
rule it uses is either a WLOG normal form of a minimum circuit or a gate-elimination consequence of
M(5..7) = 10, 13, 16 (merged in Lean, and re-derived by the same code).
It is **not** a checkable certificate: no DRAT/LRAT exists, because SAT could not even refute the
n = 6 tight case. With the merged deletion step this gives **M(9) = 21**: M(9) >= M(8) + 2 = 21, and
the 3x3 grid (L-meta-18183 at r = c = 3) has 21 gates. So Star(crown_8) = 27 and Star(crown_9) = 30.
L-meta-18153 then gives Star(crown_n) >= 3n + 3 for n >= 8.

## 0. Prior work (checked first)

- **arXiv:2603.28954, §3.4** (Krapivin, Przybocki, Subercaseaux), read in full via the HTML version.
  It gives asymptotic results only.
  - Adleman's upper bound, 2n + 2√n + O(n^{1/4}), first printed in Bloniarz's thesis.
  - Its own upper bound, 2n + √(2n) + O(n^{1/3}).
  - Sergeev's lower bounds (Diskret. Mat. 2020): 2n + √((2n−4)/3) − 19/6 in general, and
    2n + 2√(n+11) − 10 for single-level circuits (the corrected form).
  - There is no table of exact small values and no computer search for circuits. The paper's SAT
    experiments are about CNF encodings of AtMost_2.
  - None of the cited references (Bloniarz 1979, Dunne 1984, Grinchuk 1992, Wegener 1987, ...) is
    quoted with small exact values. A web search found nothing either.
- **pequalnp repo** (clone bet1/repo, `git fetch` origin/main = 048b3200, read-only).
  - No statement about Th2 on `Fin 8` or `Fin 9`, and no crown_8 or crown_9 bound, other than the
    general families.
  - The relevant merged facts:
    - 18006 / 18186 / 18242: crown_5 >= 15, crown_6 >= 18, crown_7 >= 22.
    - 10395 / 10393: no general circuits for Th2^6 with 12 gates or Th2^7 with 15 gates.
    - 18487: crown_n >= 3n + 1 for n >= 7.
    - 18153: the deletion step, M(n+1) >= M(n) + 2.
    - 18183: crown_{rc} <= 3rc + 2(r+c) − 9.
    - 18427: the rc+1 version.
    - 18262: crown_10 <= 34, i.e. M(10) <= 24.
  - **Note:** 18183 with r = c = 3 already gives M(9) <= 21, not the 22 quoted in the brief.
  - So M(8) was open. Lower bound M(8) >= 18: 10393 gives M(7) >= 16, then 18153 adds 2. Upper
    bound 19: the chain, or 18183 at 2x4.

## 1. Encodings

### 1a. SAT (th2enc.py, pysat + CaDiCaL 1.9.5). It works, but was too slow.

**Encoding.**
- Variables: one selection variable per (gate, operand pair a<b), with exactly-one.
- One op bit per gate, plus value bits on the 36 points of weight 1 and 2. The zero point is 0 for
  every wire, since there are no constants.
- The output is the last gate.

**Symmetry breaking and side constraints.**
- All wire vectors are distinct and nonzero.
- Every input and every non-output gate is used.
- Adjacent independent gates have increasing keys (a, b, op).
- First use of input j−1 comes no later than first use of input j.
- Optional "restriction budgets" (section 2).

**Calibration.**

| instance | expected | SAT result |
|---|---|---|
| n=4, s=7 | SAT | SAT, 0.0 s |
| n=4, s=6 | UNSAT | UNSAT, 0.0 s |
| n=5, s=10 | SAT | SAT, 0.8 s |
| n=5, s=9 | UNSAT | UNSAT, 49.7 s plain; 11–31 s with budgets |
| n=6, s=12 | UNSAT | **not finished in about 40 min** (CaDiCaL with and without budgets, Kissat) |
| n=7, s=16 | SAT | **not found in about 8 min** |
| n=8, s=19 | SAT | **not found in minutes** |

SAT was abandoned.

**Cross-check value.** With R2 budgets, all-solutions enumeration of the SAT encoding gives 2196
circuits at n=5, s=10 and 38 at n=4, s=7. The DFS gives the same counts under the same constraints,
and the same isomorphism classes (500 and 23) under its stronger symmetry breaking. This is the
independent check of the DFS code.

### 1b. Exhaustive DFS (th2dfs11.cpp; the n=8 case A driver is th2lift.cpp)

Gates are placed in topological order, and wire values are 36-bit masks (45-bit for n=9). The
search looks for a **minimum** circuit of size s. M(8) >= 18 (merged, and re-checked here: s <= 17
is UNSAT at the root), so any 18-gate circuit would be minimum. The rules:

- **(W1)** All n+s vectors are distinct and nonzero. Otherwise, redirect and delete: a smaller circuit
  that is right on the 36 points is right everywhere by th2_extend. The output is the last gate,
  and every input and every non-output gate is read.
- **(W2) Lex-min representative.** The orbit is input permutations × topological orders, and the key
  of a gate is (a, b, op). The order used is the greedy lex-min topological order, and no input
  transposition may give a smaller key sequence. First-use order of the inputs follows from this.
- **(B) Gate elimination.** Zeroing a set Z of inputs (|Z| <= 3) leaves a circuit for T_2^{n−|Z|}. A gate
  is "collapsed" if its restricted vector is zero or equals the restricted vector of an earlier
  wire; collapsed gates are removable. So #collapsed(Z) <= s − M(n−|Z|), using M(5..7) = 10, 13, 16.
  For n=8, s=18 the budgets are 2, 5 and 8.
- **(Z) Forced collapses.** An unused item whose vector vanishes under Z must still be read. Every
  read of it collapses, and each collapse lowers the number of such items by at most one. Hence
  cnt(Z) + #unused-zero-items(Z) <= budget.
- **(D) Transmission.** All dependence on x_k passes through the gates that read x_k. For each l ≠ k,
  some read must change between e_l and e_k+e_l: an OR read whose partner is 0 at e_l, or an AND read
  whose partner is 1 at e_l. If that fails, x_k must be read again; it then counts as pending in
  (Z), (S) and (P).
- **(S) Separation.** The target must be an AND/OR combination of the wires that can still be read.
  An item that is zero under an exhausted Z cannot be read.
- **(P) Potential.** #pending items − 1 <= #remaining gates.
- **Exact endgame** at the second-to-last gate.

| instance | nodes | time | agrees with |
|---|---|---|---|
| n=3, s=3 | 1 | instant | known |
| n=4, s=6 | 6 | instant | known |
| n=5, s=9 | 620 | instant | merged 18006 |
| n=6, s=12 | 83,009 | 0.15 s | merged 10395 / 18186 |
| n=7, s=15 | 4.98×10^7 | 31 s on 10 workers | merged 10393 / 18242 |

All five are UNSAT. On the SAT side, circuits with 4, 7, 10, 13 and 16 gates are found in 4 to
48K nodes. Each was verified by direct evaluation on all 2^n inputs (logs/found_n*s*.txt).

Without the (B)/(Z) budgets the plain search also refutes n=5, s=9 (23M nodes). That makes the
chain M(3..5) self-contained.

## 2. n = 8, s = 18

A direct run would need about 10^12 nodes, roughly 100+ hours on 11 workers. We split on the pair
restrictions instead. Budgets give at most 5 collapses for each pair {k,l}.

- **Case B: every pair has at most 4 collapses.** This is the DFS with the pair budget lowered to 4
  (M(6) overridden to 14 in the pair budget only). **UNSAT**: 2.80×10^8 nodes, 152 s wall on
  10 workers (logs/v11_n8s18_caseB/).
- **Case A: some pair {k,l} has exactly 5 collapses.** The other 13 gates then form a circuit for
  T_2^6, so it is an optimal T_2^6 circuit. All of them were enumerated (DFS n=6, s=13,
  all-solutions): 72,075 canonical circuits with 35,886 distinct gate-value sets.
  - Relabel so that {k,l} = {6,7} and C|_{67} is one of these. The non-collapsed gates of C then
    have exactly that value set on the {6,7}-free points.
  - th2lift searches each set. It keeps all the rules above except first-use and transpositions
    among inputs 0..5, whose labels are now fixed; it keeps the (6 7) transposition.
  - **Result: all 35,886 value sets UNSAT.** 3.35×10^9 nodes, 1240 s wall on 11 workers
    (logs/lift_n8s18_caseA/).
  - **Second pass:** only the 7,635 S_6-canonical value sets, which are relabelled and so give
    different search trees. **All UNSAT**: 6.19×10^8 nodes, 225 s on 11 workers
    (logs/lift_n8s18_caseA_canon/).

**Validation of the case split.**
- At n=5, s=10, case A (lift from the 2 optimal T_2^3 value sets) plus case B (pair budget 5) gives
  3825 circuits. They fall in exactly the 500 isomorphism classes found by the direct enumeration,
  which match the SAT enumeration. Value-set classes: 276 = 276.
- At n=6, s=12 and n=7, s=15 both cases are UNSAT.
- Positive controls: lifting the restricted chain at n=6, s=13 and n=7, s=16 finds circuits.
- **Completeness of the optimal-T_2^6 list**, checked by an independent route. At n=6, s=13 the case
  split (case A: lift from the 24 optimal T_2^4 value sets, all solutions; case B: pair budget 5,
  all solutions) gives 322,775 circuits. Up to S_6 they have exactly the 7,635 canonical value sets
  of the direct enumeration (72,075 circuits). Files: logs/cvs_n6s13_*.txt.
- s <= 17 at n=8 is UNSAT at the root, which is gate elimination (M(8) >= M(7) + 2). The s = 18 search
  therefore really covers every circuit of size <= 18.

**Upper bound.** 19 gates, verified on all 256 inputs (verify_circuits.py). Inputs are 0–7, wire
8+k is gate k, and the output is the last gate.

    chain:   [["and",[0,1]],["or",[0,1]],["and",[9,2]],["or",[8,10]],["or",[9,2]],["and",[12,3]],["or",[11,13]],
              ["or",[12,3]],["and",[15,4]],["or",[14,16]],["or",[15,4]],["and",[18,5]],["or",[17,19]],["or",[18,5]],
              ["and",[21,6]],["or",[20,22]],["or",[21,6]],["and",[24,7]],["or",[23,25]]]
    2x4 grid:[["or",[0,1]],["or",[8,2]],["or",[9,3]],["or",[4,5]],["or",[11,6]],["or",[12,7]],["or",[0,4]],
              ["or",[1,5]],["or",[2,6]],["or",[3,7]],["and",[10,13]],["and",[14,15]],["or",[14,15]],["and",[20,16]],
              ["or",[19,21]],["or",[20,16]],["and",[23,17]],["or",[22,24]],["or",[18,25]]]

## 3. n = 9

No search was needed. M(9) >= M(8) + 2 = 21 follows from the merged deletion step 18153 with
crown_iff_th2. As a sanity run, the DFS at n=9, s=20 with M(8) = 19 is UNSAT at the root
(logs/n9s20_M8eq19.log).

The 3x3 grid has 21 gates and was verified on all 512 inputs:

    [["or",[0,1]],["or",[9,2]],["or",[3,4]],["or",[11,5]],["or",[6,7]],["or",[13,8]],["or",[0,3]],["or",[15,6]],
     ["or",[1,4]],["or",[17,7]],["or",[2,5]],["or",[19,8]],["and",[10,12]],["or",[10,12]],["and",[22,14]],
     ["or",[21,23]],["and",[16,18]],["or",[16,18]],["and",[26,20]],["or",[25,27]],["or",[24,28]]]

So **M(9) = 21 = 2n + 3**, and crown_9 = 30.

Next open case: M(10) ∈ {23, 24}. The lower bound 23 is M(9) + 2; the upper bound 24 is 18262.
s = 23 is again "tight" relative to M(9), so the same pair split (lifting optimal T_2^8 circuits)
would apply.

## 4. Certificate status

- **No proof certificate.** The decisive computation is a custom C++ search, not SAT, so there is
  no DRAT/LRAT file. drat-trim and a standalone cadical were not installed. The SAT route itself
  never refuted n=6, s=12.
- **What is kept, reproducible:** the code (th2dfs11.cpp, th2lift.cpp), per-worker logs with node
  counts, the optimal-T_2^6 list (logs/sol_v11_n6s13.txt, logs/valsets_n6s13.txt), and the
  cross-checks.
- **Lean route (quick look only).** The repo's LRAT pipeline (Library/LRAT/*, PromiseGen
  `rep_lower_mask`) refutes a SAT encoding of a general fan-in-two crown representation on 2n
  inputs (`enc2 (n+m) s ...`). For crown_8 at 26 gates that instance is far larger than our monotone
  36-point encoding, which already failed at n=6. So the LRAT route is not feasible as it stands.
- **A plausible Lean route** is the one L-meta-10393 used for n=7: gate-elimination lemmas
  (atMostTwo, twoShare) plus a kernel-checked search certificate. Our searches (2.8×10^8 +
  3.35×10^9 nodes) are far too large for `decide +kernel` without more theory. Not attempted.

## Files

| file | contents |
|---|---|
| th2enc.py, solve.py, th2enum.py | SAT encoding, solver driver, all-solutions enumeration |
| th2dfs11.cpp | main search (earlier versions th2dfs*.cpp kept for the record) |
| th2lift.cpp, th2liftall.cpp | case-A lift search; all-solutions variant for validation |
| par11.sh, parA.sh, parB.sh | parallel launchers |
| verify_circuits.py | independent evaluation on all 2^n inputs |
| canon_check.py, vscanon.cpp | isomorphism-class and value-set-class comparisons |
| valsets.py, liftctl.py | value-set extraction and lift positive controls |
| logs/ | all run logs |
