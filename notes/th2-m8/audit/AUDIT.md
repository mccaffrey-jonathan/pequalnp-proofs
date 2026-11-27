# Audit of Bet T: M(8) = 19 (no 18-gate monotone circuit for T_2^8)

This is a skeptical review, dated 2026-11-27, of search1/: RESULT.md, th2dfs11.cpp,
th2lift.cpp and the logs.

- Nothing under betT\ was modified.
- All audit code, scripts and outputs are in audit/.
- Every binary used was compiled here, either from the betT sources (copied unchanged:
  th2dfs11.cpp, th2lift.cpp) or from code written for this audit.
- Two instrumented copies, th2audit.cpp and th2liftaudit.cpp, add rule switches and a forced-path
  replay. With no switch set they reproduce the original node counts exactly.

## Verdict

**SOUND as far as checked.** I found no soundness bug in any of these:
- the pruning rules or their combination;
- the Case A / Case B split;
- the n=6 enumeration that Case A relies on;
- the reduction from the project's Lean circuit model.

The decisive step is still an uncertified C++ search; see section 5.

Most important findings:

1. **Every rule is valid for the single canonical form the search uses.** The rules are W1, the
   greedy topological order, first-use order, input transpositions, B, Z, D, S, P and the exact
   endgame.
   - The canonical form is the lex-min over input permutations of the greedy (= lex-min)
     topological order.
   - The three symmetry rules all follow from that one form, so they cannot conflict.
   - The other rules are necessary conditions for every minimum circuit in every order and
     labelling, so they cannot conflict with the symmetry rules.
   - The code implements each rule as stated; per-rule notes are in section 1.
2. **Positive controls at the real n pass with all rules on.**
   - I built 19-gate T_2^8 circuits independently, by tree recursion, grids and random local
     search: 5,917 isomorphism classes.
   - I canonicalised each with my own canonicaliser and replayed it through the main DFS at n=8,
     s=19. **All 5,917 are accepted.**
   - I also replayed **all 127,739 Case-A instances** (circuit, pair with 6 collapses) through
     th2lift at n=8, s=19. **All are accepted.**
   - If M(8) = 19 these circuits are minimum, so an unsound pruning rule would have rejected some.
     None of the 4,699 random circuits reduces to 18 gates.
   - The harness does reject what it should. Of the 1,477 raw, un-normalised gate lists, 1,476
     are rejected by the order rules F and G. The one accepted is the DFS's own canonical output.
     Under budget mutations the code accepts exactly the circuits whose collapse profile, computed
     independently, fits the new budget.
3. **Rule ablations agree.**
   - At n=4 s=7 and n=5 s=10, dropping any single rule leaves the isomorphism classes unchanged
     (23 and 500). The rules are B, Z, D, S, P, E, transpositions, first-use and greedy.
   - At n=6 s=13, dropping Z, D, S, P or E gives the identical 72,075-circuit set. Dropping
     transpositions gives the same 18,935 classes.
   - The n=6 runs without budgets, without first-use and without greedy were not completed (too
     slow).
   - Known-UNSAT cases stay UNSAT under every weakening, at n=4 s=6, n=5 s=9 and n=6 s=12.
     That includes n=6 s=12 with no budgets at all (9.9×10^8 nodes).
   - **Case B at n=8, s=18 is UNSAT with each one of E, transpositions, S and D removed.** Each
     of the four runs covers all 10 workers, i.e. the whole Case B tree.
   - Two Case A samples at n=8 (695 value sets) are still UNSAT with several rules removed
     together.
4. **Independent checks of the n=6 list Case A depends on.**
   - An independently written brute force (full truth tables; no input symmetry at n=4, greedy
     order + first-use only at n=5) gives the same 23 classes at n=4. At n=5, s=10 it gives
     **exactly the same 1,447 circuits** as the search with every pruning rule on and
     transpositions off. It also re-proves M(3) >= 4, M(4) >= 7 and M(5) >= 10.
   - Random local search finds 1,577 classes of 13-gate T_2^6 circuits. All are among the 18,935
     enumerated classes.
   - The restricted value sets of the 127,739 n=8 Case-A instances fall into 4,565 S_6 classes, all
     present in the 7,635-set list. None is missing.
5. **The logs reproduce from source.** Re-runs give identical node counts for:
   - all 10 Case B workers;
   - all 11 workers of the Case A canonical pass;
   - Case A main-pass worker 0 (317,750,088 nodes);
   - the n=6, s=13 enumeration (68,929,856 nodes, same 72,075 circuits, same 35,886 value sets).

## 1. Rules: one finding each

Notation. The 36 points are the n singletons e_j and the C(n,2) pairs; the zero point is separate.
With no constants every wire is 0 at the zero point. "Minimum" means s <= M(n). At n=8, s=18 this
needs M(8) >= 18, which I re-derived:
- Merged 10393 states M(7) >= 16 directly for T_2. Restricting x_7 = 0 gives M(8) >= 16.
- The code then refutes s = 16 and s = 17 at the root, in 1 node each. That is the
  gate-elimination argument, and it uses only rules verified here.

RESULT.md instead cites 10393 + 18153. 18153 is a crown statement, so that route also needs
`crown_iff_th2`, which is on a fork branch (#38185) and not merged; see the provenance note under
B.

**W1: distinct nonzero vectors on the 36 points, output = last gate, all inputs and non-output
gates read.** Valid for a minimum circuit.
- A duplicate wire can be redirected and a zero wire folded. This gives a strictly smaller
  monotone circuit that agrees on the zero point and the 36 points, so by monotonicity it computes
  T_2^n.
- An unread non-output gate can be deleted. An unread input contradicts dependence on it.
- Code: tryGate rejects g = 0 and duplicates, and allows the target only at position s-1. The
  potential check at i = s-1 forces every other item, and every demand, to be consumed.
- **Correct.**

**W2a: greedy topological order.**
- For a fixed labelling, the greedy order (always place the ready gate with the smallest key) is
  the lex-min topological order: under W1, distinct gates have distinct keys.
- dfs enforces that a gate placed at i, ready from r = b-n+1 (or 0), has a larger key than every
  gate at positions [r, i). That is exactly the greedy characterisation.
- The key is (a, b, op) with a < b and AND = 0 < OR = 1, used identically in dfs and lexOK.
- **Correct.**

**W2b: first-use order.**
- Suppose j < k and x_k is read strictly before x_j in the canonical form. Apply (j k) without
  reordering. Every key before k's first use is unchanged, and the key at that position strictly
  decreases in all three cases (a < j, j < a < k, or k as the smaller operand).
- Because greedy <= any order, the transposed labelling has a strictly smaller canonical sequence,
  which is a contradiction.
- The code allows a new input only if it is u (the smallest unread input), or the pair (u, u+1)
  together.
- **Correct** (also checked at u+1 = n).

**W2c: transpositions (lexOK).**
- For used inputs j < k < u, the code transposes the labels in the current order. It rejects if
  the prefix becomes lexicographically smaller.
- This is valid by the same "greedy <= any order" argument, and a smaller prefix implies a smaller
  full sequence.
- Comparing only (a, b) is right, because op is unchanged.
- **Correct.**

Combination of the three: all three are consequences of one canonical form. The ablations NOT,
NOF and NOG leave the class sets unchanged at n=4 and n=5, and NOT does at n=6; NOF and NOG at
n=6 s=12 stay UNSAT. Two set-level checks also hold:
- With transpositions off and every pruning rule on, n=4 s=7 gives exactly the 37 circuits of my
  independent brute force (greedy and first-use only).
- n=5 s=10 gives exactly the 1,447 circuits of that brute force (section 4).

**B: budgets, #collapsed(Z) <= s - M(n-|Z|).**
- Build the reduced circuit: keep the non-collapsed gates and replace each operand by the earliest
  wire with the same restricted vector.
- A gate with a zero operand is collapsed: AND gives 0, OR copies the other operand. So each
  non-collapsed gate has two distinct non-constant representatives.
- The output's restriction is nonzero and not an input (m >= 2), so a non-collapsed gate
  represents it. The reduced circuit is therefore a clean T_2^{n-|Z|} circuit.
- The collapse count does not depend on the order: it is the number of new distinct restricted
  vectors among the gates.
- Budgets at n=8, s=18 are 2, 5 and 8 for |Z| = 1, 2, 3; Case B uses 4 for pairs.
- The bounds M(5..7) >= 10, 13, 16 come from Lean results:
  - M(6) >= 13 and M(7) >= 16 come from merged 10395 and 10393. These are stated directly for T_2,
    over FanInTwo circuits (AND, OR and NOT), a superset of Monotone2, so they apply here.
  - M(5) >= 10 comes from merged 18006 (crown_5 >= 15) plus `crown_iff_th2`.
- Provenance: per index/FRONTIER_v3.md, `crown_iff_th2` is Lean-checked on a fork branch (#38185)
  but **not merged**. So "merged in Lean" in RESULT.md is slightly overstated for M(5). This does
  not affect soundness: M(5) >= 10 is re-proved here by an independent brute force (n=5 s=9
  UNSAT) and by the code without budgets.
- Code: a gate is collapsed if gr == 0 or gr equals the restriction of any earlier wire, inputs
  included. Zkeep removes exactly the points that meet Z.
- I counted collapses independently in Python for 1,228 circuits. That count predicts exactly
  which circuits the code accepts under four budget mutations: 7=17, 5=11, 6=14, and all three.
- **Correct, no off-by-one.**

**Z: zero items, cnt + zc <= budget.**
- A gate that reads a Z-zero item collapses.
- A collapsed gate lowers zc by at most 1. If it reads two zero items it becomes a zero item
  itself (+1). Resolved demands count -1 per operand.
- A non-collapsed gate reads no zero item, so it cannot lower zc.
- At the end zc = 0, because the output's restriction is nonzero. So cnt + zc never decreases.
- Code: dz = [gr==0] - [a unused and zero] - [b unused and zero], plus the dD terms for inputs in
  Z. The commit and undo bookkeeping is symmetric.
- **Correct.**

**D: transmission / demand.**
- Between e_l and e_k+e_l the output flips. The first gate to change must read x_k together with a
  partner p that has not changed. OR then needs p(e_l) = 0 and AND needs p(e_l) = 1.
- Code: trans gets ~vb or vb on the singles, and must cover every l != k.
- A demanding input counts as pending in P, in Z (only for Z containing k, since a future read then
  collapses), and in S.
- **Correct.** NOD gives the identical solution set at n=5 and n=6.

**S: separation over readable wires.**
- For T = F(readable wires) with F monotone, every p with T(p) = 0 and q with T(q) = 1 needs some
  readable wire w with w(p) = 0 and w(q) = 1. The zero-point case is implied.
- Readability: a future read of a zero wire adds 1 collapse. It retires at most the wire's own
  pending status, and cnt + zc never decreases. So cnt + zc - [pending] + 1 <= budget is necessary
  at the time of the read.
- **Correct.** NOS gives the identical solution set at n=5 and n=6.

**P: potential, pending - 1 <= remaining.**
- Each gate consumes at most 2 pending items and adds itself; the last gate adds nothing.
- The `need` filter in dfs is the same bound applied to the two operands.
- **Correct.** NOP gives the identical set.

**Exact endgame (i = s-2).**
- The new unread gate g must be read by the last gate, which can read only one other item. So at
  most one other item can be pending. That item, or any earlier wire if none is pending, must give
  op(g, c) = T.
- Operands a and b are recounted with their new demand status.
- **Correct.** NOE gives the identical 72,075-circuit set at n=6.

**Non-soundness remarks.**
- `main` prints "root infeasible" but still runs the DFS. This is harmless, and it is why
  logs/n8_small_s.log has no result lines for s = 14..16.
- th2lift's `taken` mask is redundant: a repeated restricted value would already count as
  collapsed.
- Robustness: th2lift silently skips a line, and still counts it as done, when s - V0n > budget.
  A malformed line with fewer than 13 values would be dropped without a warning. That did not
  happen here: every line of valsets_n6s13.txt (35,886) and cvs_n6s13_direct.txt (7,635) has
  exactly 13 values, and the per-worker line counts add up to the file sizes.
- RESULT.md says the plain search refutes n=5 s=9 in 23M nodes. That looks like a figure from an
  older code version. With this code:
  - without B and Z: 124,603 nodes;
  - without any pruning: 185M nodes with transpositions, 319M without.
  The figure is stale but does not affect soundness.

## 2. Case split

**Coverage.**
- Under the budget, every pair has at most 5 collapses. Case B is "all pairs <= 4" and Case A is
  "some pair = 5", so together they cover every circuit.
- Case B overrides Mval[6] = 14, which at n=8 affects only |Z| = 2.
- "Every pair <= 4" is invariant under S_8 and under reordering, so Case B keeps the full symmetry
  breaking.

**Case A reduction.**
- Relabel so the pair is {6,7}. The 13 non-collapsed gates form a clean 13-gate T_2^6 circuit D
  (section 1, B).
- This includes the case where C's output collapses: then the earlier gate with the same
  restricted vector is D's output.
- M(6) >= 13, so D is minimum. Hence D satisfies W1, and its output is its only unread gate, so it
  is last.
- D's orbit therefore contains a lex-min member D*, and the n=6, s=13 enumeration lists it: that
  enumeration uses only rules valid for every minimum circuit in canonical form.
- Choose sigma in S_6 with sigma(D) = D* up to order. Relabelling C by sigma on 0..5 makes the set
  of non-collapsed restricted values exactly valueset(D*), which is one of the 35,886 lines.
- Nothing else is assumed about D's labelling. So no rule of the n=6 enumeration (its first-use
  order, its transpositions) is misapplied to an arbitrary relabelled restriction.

**th2lift symmetry.**
- It drops first-use order and transpositions on inputs 0..5. Dropping them is required, since V0
  is not S_6-invariant.
- It keeps the greedy order, which is valid for any fixed labelling.
- It keeps the (6 7) symmetry: Z0 and V0 are invariant under (6 7), so the lex-min over
  {id, (6 7)} is WLOG. First use of 6 before 7 follows as in W2b; lexOK2 compares the transposed
  prefix.
- The Z0 budget is min(5, 18-13) = 5, so the non-collapsed set must be all 13 values of V0.

**Second pass, over the 7,635 S_6-canonical value sets.** Redundant but valid: the lift uses no
S_6 symmetry, so any representative of each class works. canonical(valsets_n6s13) equals
cvs_n6s13_direct exactly (7,635 classes).

**Completeness of the T_2^6 list.**
- I recomputed the 35,886 value sets from my own re-run; they are identical.
- The 82 tree-family classes are all in sol_v11_n6s13.txt.
- The 1,577 random-search classes are all among the 18,935.
- The 4,565 S_6 classes of reduced value sets from the n=8 Case-A instances (60% of the list) are all in the 7,635
  list.
- At n=6, s=13, ablating Z, D, S, P, E or transpositions leaves the 18,935 classes unchanged.
- The n=6 case split (split6_AB) and the direct enumeration give the same 18,935 circuit classes.
  RESULT.md checked only value-set classes; this check is at circuit level.

## 3. Model reduction (Lean Monotone2 to the search model)

The Lean model allows:
- AND and OR gates with 0, 1 or 2 inputs: AND[] = true, OR[] = false, and fan-in 1 or a repeated
  operand is a copy;
- reads of nonexistent wires, which give false;
- an output at any index.

Take a Monotone2 circuit C of size s computing T_2^n, n >= 2. Reduce it in three steps.

1. **Fold constants and copies.** Scan the gates in order, mapping each wire either to a constant
   or to a wire of the new circuit. Inputs map to themselves and out-of-range reads to 0.
   - AND[] maps to 1 and OR[] to 0. A one-input gate or a repeated operand maps to its operand.
   - An AND with operand 0 maps to 0, and an AND with operand 1 maps to its other operand; OR is
     dual. Two equal representatives give that representative.
   - Otherwise emit op(rep a, rep b). Each old gate emits at most one new gate.
   - T_2^n is neither a constant nor a projection, so the output maps to an emitted gate. An
     out-of-range output would be the constant false, also impossible.
2. **Truncate.** Cut after the output gate and repeatedly delete unread non-output gates. No input
   is unread, because T_2^n depends on every input.
3. **Normalise to W1.** While two wires agree on the 36 points, or a gate is 0 there, redirect the
   later wire's reads to the earlier one (or fold the gate as in step 1) and delete it.
   - The restriction of every wire to {0} ∪ the 36 points is unchanged, so the circuit stays
     correct there, and by monotonicity everywhere.

Sizes never increase. The result has fan-in exactly 2, distinct operands, no constants, the output
last and every gate used, which is the search's model.

Conversely, a search circuit is a Monotone2 circuit with `inputs = [a, b]` and output = its last
wire. So M_Lean(n) = M_search(n). The lower bounds the budgets use transfer the same way.

## 4. Tests

All tests ran in WSL with g++ 13 -O3, under nice 19, with at most 8 of my processes at a time.
Raw outputs are under out\.

| # | test | result |
|---|---|---|
| 1 | Main DFS at n=8, s=19, search mode | SAT after 19 nodes (balanced-tree circuit), correct on all 256 inputs (canon.cpp evaluator) |
| 2 | Forced replay of canonical tree / grid / chain circuits, all rules on | n=4..8: 7/7, 22/22, 82/82, 308/308, 1228/1228 accepted |
| 3 | Random local search (rls.cpp) for 19-gate T_2^8 circuits | 4,699 circuits, 4,689 classes, none overlapping the tree family. All satisfy W1 (none reducible to 18). **4,689/4,689 accepted** by the forced replay at s=19 |
| 4 | Forced Case-A replay through th2lift at s=19, with V0 taken from the circuit itself | tree family 29,691/29,691 and random 98,048/98,048 accepted; also n=7: 5,396/5,396 and n=6: 982/982 |
| 5 | Harness negative controls | raw (un-normalised) gate lists: 1,476/1,477 rejected (F 1,344, G 132). The one accepted is the DFS's own output, which is already canonical. BUMP=-1: 1,227 rejected, only the grid with profile (2,5,8) accepted. Overrides 7=17 and 5=11 accept {(2,6,8), (2,5,8)}; 6=14 accepts {(2,5,8)}. All four match the independent Python collapse profiles |
| 6 | Independent brute force (brute.cpp, full truth tables) | n=2 s=1 SAT. n=3 s=3 UNSAT. n=4 s=6 UNSAT (no symmetry, 465,985 nodes). n=4 s=7: 5,316 circuits, 23 classes = th2dfs11. n=5 s=9 UNSAT (greedy + first-use only, 1.29e8 nodes). n=5 s=10 (greedy + first-use only, 2.53e9 nodes): **1,447 circuits, identical as a set to th2audit with every pruning rule on and transpositions off**, so B/Z/D/S/P/E prune no complete circuit here |
| 7 | Ablations at n=4 s=7, n=5 s=10 (each of NOZ NOD NOS NOP NOE L0 NOT NOF NOG) | n=4: the same 29 circuits for each pruning ablation; 23 classes for each. n=5: 500 classes each, equal to the SAT enumeration's 500 and to the split5 classes |
| 8 | Ablations at n=6 s=13 | full re-run = log (68,929,856 nodes, 72,075 circuits). NOZ, NOD, NOS, NOP, NOE: identical 72,075 sets. NOT: 101,894 circuits in the same 18,935 classes. L0 stopped after 7.7e8 nodes (too slow) |
| 9 | UNSAT under weakening | n=4 s=6 and n=5 s=9: UNSAT under every ablation, PRUNEOFF (W1 + symmetry only), BUMP+1 and BUMP+2. n=6 s=12: UNSAT under NOZ, NOD, NOS, NOP, NOE, NOT, NOF, NOG, L0 (9.9e8 nodes), L1, L2, BUMP+1, BUMPZ+1 and NOT+NOE+NOS |
| 10 | Mutations that should change answers | BUMP=-1 at n=5 s=10 and n=4 s=7: UNSAT (false UNSAT, as expected for an unsound tightening). Overriding the pair budget to 5 at n=6 s=13 leaves 374 circuits (as logged) |
| 11 | Case B re-run (n=8, s=18, 6=14, 10 workers, split 7) | UNSAT. All 10 node counts identical to logs/v11_n8s18_caseB |
| 12 | Case B with one rule off | NOE: 10/10 workers UNSAT (3.44e8 nodes). NOT (no transpositions): 10/10 UNSAT (9.30e8 nodes). NOS (no separation): 10/10 UNSAT (1.73e9 nodes). NOD (no demand): 10/10 UNSAT (1.04e9 nodes). So the whole Case B tree stays UNSAT with each of these rules removed |
| 13 | Case A canonical pass re-run (7,635 sets, 11 workers) | UNSAT. All 11 totalNodes identical (sum 619,139,666) |
| 14 | Case A main pass, worker 0 of 11 (3,263 sets) | UNSAT, totalNodes 317,750,088, identical |
| 15 | Case A samples with rules off | NOL2+NOF67+NOE+NOS: 348 sets UNSAT (87.9M nodes). NOD: 347 sets UNSAT (37.7M nodes). Two further samples timed out after 2000 s with no solution in the part explored (inconclusive): NOZ on 87 canonical sets, and NOL2+NOF67+NOE+NOS+NOD on 102 sets of the main list |
| 16 | Value-set lists | 35,886 value sets recomputed from the re-run: identical. canonical(valsets_n6s13) = cvs_n6s13_direct |
| 17 | Random local search for 18-gate T_2^8 circuits | 0 found in 1.4e10 moves. The same budget found 4,699 at 19 gates. Weak evidence only |
| 18 | Smaller sizes at n=8 | s=16 and s=17: UNSAT at the root, in 1 node each |
| 19 | Upper bounds | chain, 2x4 grid and 3+3+2 grid (19 gates, n=8) and the 3x3 grid (21 gates, n=9) verified on all inputs |

## 5. Residual risk

- **No certificate.** Soundness rests on reading the C++ line by line and on testing it. An
  implementation bug that never shows at n <= 7 and never touches the 19-gate controls cannot be
  ruled out in principle. The controls are diverse, though: 5,917 classes, 127,739 lift instances,
  and every rule check is evaluated along each replayed path.
- **Lean lower bounds not re-checked.** The budgets assume M(5) >= 10, M(6) >= 13 and M(7) >= 16.
  I did not re-check these Lean proofs. M(5) >= 10 is re-proved here by brute force. M(6) >= 13
  follows from the n=6 s=12 search with no budgets at all (L0: W1, D, S, P, E and symmetry only),
  given M(6) >= 12 from gate elimination.
- **Positive controls are at s=19, not s=18.** They run every rule through the real n=8 code paths,
  but with s=19 budgets. 1,226 of the 1,228 tree-family circuits sit exactly on the s=19
  budget boundary: their collapse profile is (3,6,9). So any off-by-one that tightens B or Z would
  have rejected them. The budget-mutation tests (#5) show that budgets are computed and compared
  exactly.

## 6. Files (all in audit/)

| file | purpose |
|---|---|
| th2dfs11.cpp, th2lift.cpp, th2liftall.cpp | unmodified copies of the betT sources, compiled to bin\ for the re-runs |
| th2audit.cpp | th2dfs11 plus rule switches (NOZ NOD NOS NOP NOE NOG NOF NOT, BUMP, BUMPZ) and a FORCE= replay mode that names the rejecting rule |
| th2liftaudit.cpp | th2lift plus a FORCE= replay mode and switches (NOZ NOD NOS NOE NOL2 NOF67) |
| canon.cpp | independent canonicaliser (lex-min over S_n, or {id, (n-2 n-1)}, of the greedy order), full truth-table check and W1 check |
| brute.cpp | independent brute force on full truth tables (mode 0: no symmetry; mode 1: greedy order + first-use only) |
| gen_tree.py | tree-recursion generator of (3n-5)-gate T_2^n circuits (4 variants per node) |
| rls.cpp | randomised local search for s-gate T_2^n circuits |
| lift_prep.py | extracts Case-A instances (pair, relabelled circuit, V0) from circuits |
| vsc.cpp | S_n-canonical form of value sets (same convention as betT/vscanon.cpp) |
| run_*.sh | launchers for every run in section 4; outputs in out\ |
