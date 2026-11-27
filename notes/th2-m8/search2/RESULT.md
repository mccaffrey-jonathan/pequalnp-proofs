# Independent check of M(8) = 19 (monotone fan-in-2 AND/OR circuits for T_2^8)

Work dir `search2/`. Nothing under `search1/` was opened.
One C++ program, `th2search.cpp`, written from scratch for this check. All runs were in WSL
under `nice -n 19`, with at most 10 search processes at a time. Every PID is recorded in
`out/*.pids` and nothing is left running.

## Verdict

**UNSAT at n = 8, s = 18 is confirmed, so M(8) = 19** (assuming no bug in this code; see the
cross-checks). No 18-gate circuit exists. The lift over all 310,633 S_7-classes of optimal
T_2^7 value sets found no 18-gate T_2^8 circuit: 2,474,741,960 nodes in total, 0 solutions.
The upper bound 19 is witnessed by 279,758 19-gate circuits found by the same machinery
(s = 19 control), each evaluated on all 256 inputs.

The route is the **single-input-zeroing decomposition**: zero one input, which collapses
exactly 2 gates, and lift the remaining optimal T_2^7 circuit. It is not the pair-restriction
split. OPT(7) was enumerated from scratch, recursively.

Side number: optimal (13-gate) T_2^6 circuits have **7,635** S_6-classes of value sets (13
vectors on the 21 nonzero points of weight <= 2). Two independent ways give this number:
full direct enumeration, and lift plus case B. OPT(7) has 310,633 S_7-classes.

## Route used: single-input zeroing, not the pair split

1. Suppose an 18-gate circuit C computes T_2^8. Gate elimination says every input has at most
   18 - M(7) = 2 collapsed gates. The first-gate lemma (RULES.md) says some input has at least
   2. So some input, relabelled x_7, has exactly 2. The other 16 gates restrict to a 16-gate
   T_2^7 circuit on x_0..x_6, which is optimal. Its value set V (16 vectors on the 28 nonzero
   points of weight <= 2) lies in OPT(7), the list of S_7-classes of value sets of 16-gate
   T_2^7 circuits. Relabel x_0..x_6 so that V is the stored representative.
2. `lift -n 8 -s 18 -c 2` searches every 18-gate 8-input circuit whose gates restrict under
   x_7 = 0 to the 16 elements of V (each exactly once) plus exactly 2 collapsed gates. It
   uses rules R1-R6 and R9 and no symmetry breaking, because the labelling is already fixed.
3. OPT(7) is never built from a full 16-gate search, which was measured as too slow. It is
   the union of these parts:
   - **case A** (some input has 3 = 16 - M(6) collapses, so the other 13 gates form an optimal
     T_2^6 circuit): `lift -n 7 -s 16 -c 3` from OPT(6);
   - **case B** (every input has <= 2 collapses), split by exact collapse counts:
     - **B1**, some pair has 6 = 16 - M(5) collapses: `lift -t 2 -c 6` from OPT(5), cap1 2;
     - **B2a**, all pairs <= 5 and some triple has 9 = 16 - M(4): `lift -t 3 -c 9` from
       OPT(4), caps 2/5;
     - **B2b**, singles <= 2, pairs <= 5, triples <= 8: direct search with these caps.
   OPT(6) is lift(OPT(5), c=3) together with a direct case-B search at n = 6. OPT(5), OPT(4)
   and OPT(3) come from full direct enumeration. The same scheme was cross-checked against
   full direct enumeration at n = 5 and n = 6, and the case-B cascade against the direct
   case-B search at n = 6.

## Rules

The full statements and proofs are in `RULES.md`, which is part of this report. In short:

| rule | content | justification |
|------|---------|---------------|
| model | wires = 0/1 vectors on the weight-<=2 points; correct iff output = target | th2_extend (re-proved) |
| R1 | gate vectors nonzero, pairwise distinct, not inputs; operands distinct | minimality (replace and propagate; output vector unchanged) |
| R2 | new vector > every gate placed after its later operand | necessary condition of the unique lex-least (greedy) topological order |
| R3 | #unread wires - 1 <= gates left; all inputs read; output unique sink | minimality; T_2^n depends on every input |
| R4 | target only as the last gate | R1 + R3 |
| R5 | for 1<=\|Z\|<=n-2: #collapsed_Z (exact) <= s - M(n-\|Z\|) | gate elimination (re-proved) |
| R6 | + ceil(u0_Z/2) future collapses from unread zero-restricted wires | R3 + definition of collapse |
| R7 | prefix <=lex greedy(pi(prefix)) for all pi in S_n, depths <= 5 | canonical (lex-least) input labelling |
| R7L | same, pi over permutations of the zeroed inputs, all depths (lift mode) | those inputs are interchangeable in a lift |
| R9 | 2-gate and 1-gate completion lookahead (`-la`) | consequence of R1, R3, R4 |
| L1 | lift filter: restriction is an unused element of V, or collapsed (<= c) | exact collapse test for the zeroed inputs |
| caps | `-cap1`, `-cap m:v`: case conditions B, B1/B2a/B2b | exact collapse counts define the cases |
| deletion | some input has >= 2 collapses, so M(n) >= M(n-1)+2 | first-gate lemma (re-proved) |

The M values used by R5 come from a bootstrap with this program: M(2) = 1 by hand, then
M(3) = 4, M(4) = 7, M(5) = 10, M(6) = 13, M(7) = 16 (table below).

## Calibration (all with the same program)

Direct searches (exact sizes; R1-R7 with canonical check depth D = min(n,5); R6 = `-fz`,
R9 = `-la` where marked). "UNSAT" = no circuit with exactly s gates in normal form; with
M(n) >= M(n-1)+2 this gives M(n) >= s+1.

| n | s | result | nodes | time | notes |
|---|---|--------|-------|------|-------|
| 3 | 3 | UNSAT | 8 | 0.00 s | |
| 3 | 4 | SAT | 29 | 0.00 s | 2 circuits, 2 S_3-classes |
| 4 | 5 | UNSAT | 15 | 0.00 s | |
| 4 | 6 | UNSAT | 333 | 0.00 s | |
| 4 | 7 | SAT | 7,209 | 0.00 s | 28 circuits, 18 S_4-classes (OPT(4)) |
| 5 | 8 | UNSAT | 49 | 0.00 s | |
| 5 | 9 | UNSAT | 34,450 / 8,793 (R6) | 0.01 s | required refutation |
| 5 | 10 | SAT | 4,975,715 / 1,587,026 (R6) | 1.1 s | 690 circuits, 276 S_5-classes (OPT(5)) |
| 6 | 11 | UNSAT | 542 | 0.01 s | |
| 6 | 12 | UNSAT | 21,525,553 / 4,365,376 (R6) / 1,769,766 (R6+R9) | 6.6 s / 3.6 s / 3.5 s | required refutation |
| 6 | 13 | SAT | see OPT(6) | | 7,635 S_6-classes |
| 7 | 15 | UNSAT | 8,829,983,824 (R6) | 12,695 worker-s, 43 min wall on 5 workers | required refutation |
| 7 | 16 | SAT | 3,031,401,752 (case-A lift) | 1,229 s wall on 4 workers | 5,851,618 circuits found, each verified on all 128 inputs |

## OPT(6), OPT(7) and cross-checks

| set | how | classes | nodes | time |
|-----|-----|---------|-------|------|
| OPT(3) | direct, n=3 s=4 | 2 | 29 | 0 s |
| OPT(4) | direct, n=4 s=7 | 18 | 7,209 | 0 s |
| OPT(5) | direct, n=5 s=10 | 276 | 1,587,026 | 0.7 s |
| OPT(5) check | lift(OPT(4), c=3) 268 U case B 8 | 276 (equal) | 243,750 + 26,517 | 0.1 s |
| OPT(6) case A | lift(OPT(5), c=3) | 7,584 | 22,890,676 | 13.8 s |
| OPT(6) case B | direct, cap1=2 | 51 | 51,950,761 | 5 s on 10 workers |
| OPT(6) | union (disjoint) | **7,635** | | |
| case B(6) check | B1 = lift -t 2 from OPT(4), c=6: 47; residual caps 2/5: 4 | 51 (equal) | 8.1 M + 8.5 M | 14 s |
| OPT(6) check | full direct enumeration n=6 s=13 | 7,635 (equal) | 672,342,839 | 990.6 worker-s on 5 workers |
| OPT(7) case A | lift(OPT(6), c=3) | 308,755 | 3,031,401,752 | 1,229 s on 4 workers |
| OPT(7) B1 | lift -t 2 -c 6 from OPT(5), cap1 2 | 1,519 | 553,163,443 | 685.5 worker-s (20 parts) |
| OPT(7) B2a | lift -t 3 -c 9 from OPT(4), caps 2/5 | 286 | 1,683,968,375 | 3,890 worker-s (18 parts) |
| OPT(7) B2b | direct, caps 2/5/8 | 73 | 10,596,659,589 | 31,979 worker-s (40 parts) |
| OPT(7) | union | **310,633** | | |

Brute-force canonical forms (minimum over all n! permutations, `checksets`) agree with the
invariant-based canonical form for OPT(5) (276), OPT(6) (7,635) and OPT(7) (case A: 308,755, case B: 1,878, i.e. no two stored representatives
are in the same S_7-orbit), and every stored
value set passes the realisability check (each vector is AND/OR of two distinct earlier
wires, target present, all distinct, none 0 or an input).

## The n = 8, s = 18 run

`lift -n 8 -s 18 -c 2 -M 0,0,1,4,7,10,13,16 -fz -la` over every class of OPT(7)
(310,633 bases, run as two jobs: `liftA7.canon` split into 10 parts by base index, and
`caseB7.canon` as a single part). No partial circuit with more than 15 gates survives in any
of these lifts (see the depth profiles in `out/L18*_8_w*.log`):

| bases | result | nodes | worker time | wall |
|-------|--------|-------|-------------|------|
| case A (308,755) | UNSAT (0 bases lift) | 2,358,297,616 | 3,190 worker-s | ~5.5 min on 10 workers |
| case B (1,878) | UNSAT (0 bases lift) | 116,444,344 | 165 s | 165 s, 1 worker |

Within each lift the rules are R1-R6, R9 and the exact x_7-collapse filter (L1); every
other input is bounded by R5 (<= 2 collapses), pairs by <= 5, triples <= 8, etc.

## Lift calibration and positive controls

| run | expected | result | nodes | time |
|-----|----------|--------|-------|------|
| n=5 s=9, lift c=2 from OPT(4) | UNSAT | UNSAT | 8,563 | 0.00 s |
| n=6 s=12, lift c=2 from OPT(5) | UNSAT | UNSAT | 360,929 | 0.21 s |
| n=7 s=15, lift c=2 from OPT(6) | UNSAT (same decomposition as the n=8 run, one level down) | UNSAT | 25,920,685 | 22.7 worker-s (the direct refutation needed 12,695 worker-s) |
| n=6 s=13, lift c=3 from OPT(5) | SAT | SAT, 94,265 circuits, 7,584 classes | 22,890,676 | 13.8 s |
| n=7 s=16, lift c=3 from OPT(6) | SAT | SAT, 5,851,618 circuits, 308,755 classes | 3,031,401,752 | 1,229 s on 4 workers |
| **n=8 s=19, lift c=3 from OPT(7)** (`-first`: stop at the first circuit per base) | SAT | SAT for every base tried: all 1,878 case-B bases and the 277,880 case-A bases of 9 of the 10 parts lift, giving 279,758 distinct 19-gate circuits (one per base), each verified on all 256 inputs; 30 printed ones also re-verified by `verify_circuit.py` | 6,055,536,650 | 8,354 worker-s |

For s = 19 the same decomposition reads: some input has 19 - M(7) = 3 collapses (allowed
now) and the other 16 gates are an optimal T_2^7 circuit, i.e. `lift -c 3`. (It only finds
19-gate circuits that have such an input, which is all a positive control needs; e.g. the
chain circuit zeroed at x_0 has 3 collapses.) Every circuit the program reports is
evaluated on all 2^n inputs inside the program (gate by gate on the actual assignment,
independently of the vector representation); printed circuits were re-checked with
`verify_circuit.py`.

## Reduction from the Lean circuit model (size never increases)

Lean model (as specified): gates with fan-in <= 2 over AND/OR; AND[] = true, OR[] = false
(fan-in 0 = constant); fan-in 1 = copy; a repeated operand is allowed; reading an
out-of-range wire gives false; the output may be any wire index.

Search model: every gate is AND or OR of two *distinct* earlier wires (inputs or gates),
no constants, the output is the last gate; additionally (normal form, see RULES.md) all gate
vectors on the weight-<=2 points are distinct, nonzero and different from the inputs, and
every non-output wire is read.

Given a Lean circuit C with s gates computing T_2^n (n >= 3):

1. **Out-of-range reads.** Every operand read that the Lean semantics evaluates to false
   (an index outside the wires available to that gate, or outside the circuit) is replaced
   by the constant false. The function computed is unchanged.
   (If the model let a gate read a later in-range gate, evaluation would still have to be
   well founded; then the dependency relation is a DAG and the gates can be renumbered in a
   topological order without changing their number. Out-of-range reads are constants.)
2. **Constant/copy propagation, gate by gate in order.** Each gate becomes exactly one of:
   constant true, constant false, a copy of an earlier non-constant wire, or a genuine
   2-input gate on two distinct non-constant wires:
   AND[] = true, OR[] = false; op[a] = a; op[a,a] = a; AND(false,y) = false, AND(true,y) = y,
   OR(true,y) = true, OR(false,y) = y (operands that are copies are first replaced by their
   source). Constant and copy gates are deleted and their readers redirected. Every gate
   maps to at most one genuine gate, so the size does not increase, and every wire computes
   the same function as before.
3. **Output.** T_2^n is not constant and is not an input (T_2^n(e_i) = 0 != 1 = x_i(e_i)),
   so the output wire resolves to a genuine gate. Gates that are not ancestors of it are
   deleted, and the remaining gates are listed in a topological order ending with it.
4. **Normal form (vector model).** Pass to vectors on the weight-<=2 points. If a gate
   vector is 0, replace the gate by false and repeat step 2; if it equals an input or an
   earlier wire, redirect its readers to that wire and delete it; delete unread gates.
   Each step keeps the output vector equal to the target (it changes no vector on the
   weight-<=2 points), so by th2_extend the circuit still computes T_2^n, and each step
   only removes gates.

The result is a search-model circuit with <= s gates. So "no 18-gate search-model circuit
for T_2^8" (with M(8) >= 18 known, a minimum one would have exactly 18 gates and satisfy
the normal form) implies that no Lean circuit with <= 18 gates computes T_2^8. Conversely,
the 19-gate circuits found here are literally Lean circuits (fan-in 2, earlier operands,
output = last wire).

## Budget, process hygiene, caveats

- Wall time was about 3 h (02:50 to about 05:45). The largest jobs were B2b (8.9 worker-h),
  the n = 7, s = 15 direct refutation (3.5 worker-h), the n = 8 lifts (about 1 worker-h for
  s = 18 and about 2.5 worker-h for the s = 19 control), and case A at n = 7 (1.3 worker-h).
- An earlier launch of B2b was lost when its controlling WSL session ended. Three of its
  parts (w1, w3, w4) had completed with binary t14 and were kept. The direct-search code was
  identical apart from options unused there. The other parts were rerun with t16.
- One s = 19 control part (L19A w9) was stopped on purpose, to free a slot for the case-B
  lift. So the s = 19 control over case A covers 9 of its 10 parts.
- The verdict rests on: (i) this program's correctness; (ii) the soundness of the rules
  (proofs in RULES.md); (iii) completeness of OPT(7). For (iii), the same
  enumeration scheme reproduces the full direct enumeration exactly at n = 5 (276) and
  n = 6 (7,635). The case-B cascade reproduces the direct case-B search exactly at n = 6.
  All OPT(7) parts are pairwise disjoint and have the collapse profiles their definitions
  require (case A: max single = 3; B1: max single 2, max pair 6; B2a: 2/5/9; B2b: 2/5/<=8).
  The n = 7, s = 15 refutation agrees between the direct search (8.8 G nodes) and the same
  lift decomposition that is used at n = 8 (26 M nodes).

## Files

- `th2search.cpp` -- the whole search (modes `direct`, `lift`, `canon`, `checksets`, `profile`).
  Binaries `t16_z1/z2/z4` (ZW = 1/2/4 words of Z-bitmaps for n <= 6 / 7 / 8) were used for
  the final runs; earlier tags `t2`..`t15` differ only by the options added on the way
  (R6, caps, R9, multi-variable lift, R7L); every option is off unless its flag is given.
- `build.sh` (normal build), `build_pgo.sh` (not used for results).
- `RULES.md` -- search model and every pruning rule with its justification.
- `REDUCTION.md` -- Lean circuit model -> search model without increasing size.
- `verify_circuit.py` -- independent Python re-evaluation of printed circuits on all 2^n inputs.
- `prun.sh`, `pparts.sh`, `jobq.sh`, `queue.sh`, `sample.sh`, `summ.sh`, `pcanon.sh`,
  `assemble7.sh`, `xcheck.sh`, `cascade6.sh`, `check6.sh`, `checks7.sh`, `n8B.sh` -- run/merge/check
  scripts; `jobs*.txt` job lists.
- `out/` -- all logs (`*_w<i>.log` stdout incl. node counts and printed circuits,
  `*.err` progress), raw value sets (`*.txt`, `*.raw`) and class lists (`*.canon`):
  `full3/4/5.canon` = OPT(3), OPT(4), OPT(5); `opt6.canon` = OPT(6);
  `liftA7.canon`, `B1_7.canon`, `B2a7.canon`, `B2b7.canon`, `caseB7.canon`, `opt7.canon` = OPT(7);
  `L18A_8_*`, `L18B_8_*` = the n = 8, s = 18 lifts; `L19A_8_*`, `L19B_8_*` = s = 19 controls.

