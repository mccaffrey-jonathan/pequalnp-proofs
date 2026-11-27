# M(8) = 19: monotone circuit size of "at least 2 of 8"

M(n) is the least number of fan-in-2 AND/OR gates (no NOT, no constants) in a circuit computing
T_2^n, "at least 2 of the n inputs are 1". This folder holds the evidence that **M(8) = 19**.

**It is a computer-search result. It is not Lean-checked and has no certificate.** Two independent
programs agree, and an audit of the first found no problem; either could still have a bug.

## Claim and consequences

- No 18-gate circuit computes T_2^8. 19 gates suffice: the chain and the 2x4 grid in
  search1/RESULT.md, both evaluated on all 256 inputs.
- With `crown_iff_th2` (fork branch `crown-3n-plus-2`, Lean-checked, not merged),
  Star(crown_n) = n + M(n). So Star(crown_8) = 27.
- L-meta-18153's deletion step, Star(crown_{n+1}) ≥ Star(crown_n) + 3, then gives
  Star(crown_n) ≥ 3n + 3 for all n ≥ 8.
- M(9) = 21: the deletion step gives ≥ 21, and the 3x3 grid (L-meta-18183) gives ≤ 21.

## Model

By `th2_extend` (same fork branch), a monotone circuit computes T_2^n if and only if it does so on
the inputs of weight at most 2. So each wire is recorded as a vector on the 36 inputs of weight 1
or 2.

Any circuit in the project's `Monotone2` model reduces to the clean search model without adding
gates. Fold constants, fan-in-1 gates, repeated operands and out-of-range reads, then drop
duplicate and all-zero wires. In the clean model every gate has two distinct operands and the
output is the last gate. See search2/REDUCTION.md and audit/AUDIT.md section 3.

## The two searches

- **search1/** (the original): a depth-first search over minimum circuits in a canonical form,
  pruned by gate elimination and several other rules. Gate elimination uses M(5), M(6), M(7) =
  10, 13, 16, which the code re-derives. It splits on input pairs.
  - Case B, no pair collapses 5 gates: UNSAT, 2.8×10^8 nodes.
  - Case A, some pair collapses exactly 5: the other 13 gates are an optimal 6-input circuit.
    Lifting all 35,886 of their value sets (7,635 S_6-classes) to 8 inputs is UNSAT, 3.35×10^9
    nodes. A second pass over the 7,635 class representatives is also UNSAT, 6.19×10^8 nodes.
  - Write-up: search1/RESULT.md.
- **search2/** (blind re-implementation, written without seeing search1): for some input, zeroing
  it collapses exactly 2 gates, so the other 16 gates are an optimal 7-input circuit.
  - OPT(7), the 310,633 S_7-classes of optimal 7-input value sets, was enumerated from scratch.
  - Lifting every class to 8 inputs at 18 gates is UNSAT, 2.47×10^9 nodes.
  - It finds the same number of classes (7,635) at 6 inputs.
  - Rules and proofs: search2/RULES.md. Write-up: search2/RESULT.md.
- **audit/AUDIT.md**: a skeptical audit of search1 (not of search2). It reviews every pruning rule
  and the case split.
  - Positive control: with every rule on, the search accepts all 5,917 independently built
    classes of 19-gate circuits for 8 inputs.
  - Ablation: dropping any single rule changes no small-case answer, where the run finished.
  - An independent brute force at 5 inputs gives exactly the same circuits as search1 with input
    transpositions off.
  - Re-runs reproduce the logged node counts for Case B, for the 7,635-class pass, for one of the
    11 workers of the 35,886-set pass, and for the 6-input enumeration.

## What is Lean-checked and what rests on the search

- **Lean-checked** (fork branch `crown-3n-plus-2`, file `Helpers/CrownComposed.lean`, not merged):
  Star(crown_n) ≥ 3n + 2 for n ≥ 7 (`crown_lower_3n2`), Star(crown_6) = 19 and Star(crown_7) = 23
  (`repSize_crown6`, `repSize_crown7`), `th2_extend`, and `crown_iff_th2`.
- **Search only** (this folder): M(8) = 19, and everything derived from it here: Star(crown_8) = 27,
  Star(crown_n) ≥ 3n + 3 for n ≥ 8, M(9) = 21, Star(crown_9) = 30, and M(10) ≥ 23.

## Exact node counts of the deciding runs

Totals summed from the per-worker summary lines of the run logs (logs not included).

| run | workers | result | nodes |
|---|---|---|---|
| search1, case B (no pair collapses 5) | 10 | UNSAT on every worker | 280,404,902 |
| search1, case A, all 35,886 value sets | 11 | UNSAT on every worker | 3,347,493,001 |
| search1, case A, 7,635 class representatives | 11 | UNSAT on every worker | 619,139,666 |
| search2, lifts of the 308,755 case-A classes of OPT(7) | 10 parts | UNSAT, 0 bases lift | 2,358,297,616 |
| search2, lifts of the 1,878 case-B classes of OPT(7) | 1 | UNSAT, 0 bases lift | 116,444,344 |
| search2, total | | | 2,474,741,960 |

SHA256SUMS in this folder lists the sha256 of every other file here.

## Notes on the write-ups

- Internally, search1 was "betT", search2 "betT2", and the repo clone "bet1/repo".
- search1/RESULT.md says the bounds M(5..7) are "merged in Lean". M(6) ≥ 13 and M(7) ≥ 16 are
  (L-meta-10395, L-meta-10393). M(5) ≥ 10 also needs `crown_iff_th2`, which is not merged; the
  search re-derives it.
- search1/RESULT.md quotes 23M nodes for refuting 5 inputs at 9 gates without budgets. That figure
  is stale: the audit measured 124,603 (AUDIT.md section 1).
- The "brief" mentioned in search1/RESULT.md is the task description the search was given.

## Running it

The C++ files are single-file programs: search1 and audit build with `g++ -O3 -march=native`,
search2 with search2/build.sh. The shell scripts are the launchers that were used, run in WSL from
the folder named on their first line; paths in them were rewritten to these folder names. Raw
logs, about 1 GB, are not included. The node counts quoted above are in the RESULT.md files and
AUDIT.md.

— Jonathan McCaffrey, assisted by Claude Opus 5.5, Qwen 3.8 27B
