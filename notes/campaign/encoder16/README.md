# Binary encoder on 16 one-hot inputs (desk unit L-meta-19061)

L-meta-19061 asks for an AND/OR circuit of fan-in at most two (`Monotone2`) with at most 21 gates that has,
for each bit v < 4, a wire equal to bit v of the index on the 16 one-hot inputs. The desk holds 22 and
merged L-meta-12408 shows that OR-only circuits on inputs 1..14 need at least 20. We did not find a
21-gate circuit and handed the unit back. What we have:

| File | What |
|---|---|
| `OrOnly22.lean` | **Lean:** with OR gates only (fan-in at most two), no circuit of at most 21 gates has the four bit wires (`PNPFork.OrOnly22.or_only_encoder16_ge22`). Uses merged L-meta-12408 and erase lemmas copied from merged L-meta-17539 |
| `Encoder16Or22.lean` | **Lean:** a 22-gate OR-only circuit with the four bit wires (`PNPFork.OrOnly22.or_only_encoder16_le22`) |
| `build_or22.log`, `build_le22.log` | output of `lake env lean` on each file (Lean 4.36.0, pinned Mathlib, upstream main eed2f396c): `#print axioms` lists only standard axioms (`propext`, `Classical.choice`, `Quot.sound` for the bound; `propext` for the circuit) |
| `enc4.py`, `core_runs/` | the split exact search (see the update below) and its outputs for the 11-input core at G = 1 to 13 |
| `enc5.py`, `enc6.py`, `core_runs/core_G13_sym.log`, `core_runs/core_G14_sym*` | the symmetry split (see the newest update below) and its outputs at G = 13 (7 cases) and G = 14 (462 cases); `enc6.py` only adds solver names |
| `enc3.py`, `enck.py`, `anneal.py` | the exact SAT search (PySAT: CaDiCaL, Glucose; `enck.py` takes a bit count `--k=K`) and the annealing search on the 11-input core |

So **with OR gates only, 22 is the least size**, and a 21-gate circuit, if there is one, must use AND gates.

## The OR-only argument (as formalized in `OrOnly22.lean`)

On the one-hot input e_p a wire is true or false; write S_w for the set of p where wire w is true. An OR
gate's set is the union of its inputs' sets. Target v is B_v = {p : bit v of p is 1}; the four targets
share only 15, and 0 is in none of them.

- Some gate reads input 15 (otherwise every wire is false on e_15).
- If two gates read input 15, each of them equals another wire (or is false) on the rows e_1..e_14.
- If only one gate g reads input 15, then g's set lies inside the set of every wire other than input 15
  that is true on e_15, in particular inside all four targets, so S_g = {15}. Then g is false on e_1..e_14.
  No target equals {15}, so some gate reads g, and on e_1..e_14 it equals another wire (or is false).
- Erasing those two gates and dropping inputs 0 and 15 gives a circuit for L-meta-12408's statement
  (inputs 1..14) with at most 19 gates, which L-meta-12408 rules out.

## A reduction for AND/OR circuits (paper, not Lean)

The least size equals the least size for the **core**, the 11 inputs with at least two bits set
(3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, targets B_v minus 2^v), **plus 4**.

- Take the inputs 1, 2, 4, 8 one at a time. Output v is true on e_{2^v} and false on e_0, so some
  remaining gate reads input 2^v directly. On the rows still kept, that gate is a copy of another wire or
  false, so it can be removed. That gives core ≤ full − 4.
- In the other direction, OR-ing input 2^v onto core output v adds one gate (the core outputs are false
  when all 11 inputs are false): full ≤ core + 4.

So "at most 21" is the same as "at most 17" for the core. Input 0 is never needed either.

## Update (Sun 29 Nov, evening): the core needs at least 15 gates, so the unit needs at least 19 (solver plus the reduction, not Lean)

`enc5.py` is `enc4.py` with a symmetry split. Permuting the 4 bits maps the 11 core inputs to themselves and the 4
targets to each other, so we may rename bits. The first gate is an OR of two core inputs, and under the 24 bit
permutations the 55 pairs fall into 7 classes: (0,1), (0,3), (0,7), (0,8), (0,10), (3,6), (3,10), of sizes 12, 12,
3, 12, 6, 6, 4 (positions in the core list, as above). `--symcube=A,B` fixes the first gate to the class
representative OR(A, B). We keep that gate first and sort the other gates as before, so only the order constraint
between the first two gates is dropped. The second gate reads inputs or the first gate, and an AND there is a copy of
an input or empty, so it is an OR of two of those 12 wires: `--g1=C,D` with C < D <= 11 (wire 11 is the first gate),
66 choices. That gives 7 x 66 = 462 cases (`core_runs/core_G14_sym_jobs.txt`). Each result comes from one SAT solver
(CaDiCaL 1.5.3 via PySAT) with no proof certificate.

- G = 13, split by the first gate's class only (7 cases): all unsatisfiable, 6.7 CPU-hours in all
  (`core_runs/core_G13_sym.log`). This agrees with the 55-cube run below.
- G = 14 (462 cases): all unsatisfiable (`core_runs/core_G14_sym.log`). 459 finished under our 3-hour cap, the
  longest in 2.9 hours. Three were stopped at the cap and rerun with a longer cap; each was unsatisfiable, in 2.0 to
  2.3 hours (`core_runs/core_G14_sym_reruns.log`; a second solver, CaDiCaL 1.9.5, also answered one of them). About
  350 CPU-hours in all, counting the stopped runs and the reruns.

So the core needs at least 15 gates, and by the reduction above (4 more gates) the unit needs at least 19. The least
known circuit has 22 gates, so 19 to 21 stay open. G = 15 would take roughly 50 times the CPU time of G = 14, as the
14-gate run took about 50 times as long as the 13-gate run with the symmetry split (7 cases at 13, 462 at 14).

## Update (Sun 29 Nov): the core needs at least 14 gates, so the unit needs at least 18 (solver plus the reduction, not Lean)

`enc4.py` is `enc3.py` with a split on the first gate. On one-hot rows, an AND gate that reads an input is a copy of
that input or empty, so a minimum circuit has none. This already follows from the other constraints; `enc4.py` adds it
as a clause, and it gave no measurable speed-up. So the first gate is an OR of two inputs. `--cube=A,B` fixes it to
OR(A, B), and the 55 pairs A < B cover every circuit. A and B are positions 0 to 10 in the core list
3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, so `c_0_1` is OR(x3, x5). Running the 55 cases in parallel is what made
G = 12 and 13 feasible. Each result comes from one SAT solver (CaDiCaL via PySAT) with no proof certificate.

- G = 1 to 11: unsatisfiable, at most 21 s each (`core_runs/core_G1-11.log`).
- G = 12: unsatisfiable in all 55 cubes, 1.4 CPU-hours in all, at most 140 s each (`core_runs/core_G12_cubes.log`).
- G = 13: unsatisfiable in all 55 cubes, 25.4 CPU-hours in all, at most 52 minutes each (`core_runs/core_G13_cubes.log`).

So the core needs at least 14 gates. By the reduction above (4 more gates), every `Monotone2` circuit with the four
bit wires on the 16 one-hot inputs has at least 18 gates. The bound in the section below was 16. The least known
circuit has 22 gates, so 18 to 21 stay open. G = 14 would cost roughly 20 times the CPU time of G = 13, since 13 took
about 18 times as long as 12.

## Searches (a weak lower bound, no 17-gate circuit)

`enc3.py G SOLVER --core` asks for a core circuit of exactly G gates in which every gate is used, all wires
are distinct, nonempty and not the full set, and consecutive gates that do not depend on each other are in
lexicographic order of their inputs. A minimum circuit can be brought to this form.

- G = 10 and 11: unsatisfiable (CaDiCaL, under a minute each). Fewer than 10 gates cannot connect the 11
  inputs (any two targets share an input), so the core needs at least 12 and the unit at least 16 (solver
  plus paper reduction, not Lean). G = 18: satisfiable in seconds; that circuit plus 4 gates is
  `Encoder16Or22.lean`.
- G = 12 to 17: no answer within the time limits (10 to 60 minutes per run; G = 17 also with Glucose).
- `anneal.py` at 17 gates: 8 runs of 30 minutes; the best circuits missed one element of one target.

## Other k: the row/column construction (paper and solver, not Lean)

For k bits on 2^k one-hot inputs, split k = a + b (high bits, low bits) and view the inputs as a 2^a by 2^b
grid. With OR gates: build the 2^a − 1 nonzero rows (each an OR of 2^b inputs, 2^b − 1 gates) and the
2^b − 1 nonzero columns (2^a − 1 gates each); the high bits are then an encoder on the rows and the low bits
an encoder on the columns. So T(k) = 2(2^a − 1)(2^b − 1) + T(a) + T(b) with T(1) = 0, and for every split
this gives **T(k) = 2^(k+1) − 2k − 2**: 0, 2, 8, 22, 52, 114 for k = 1..6. At k = 4 this is the 22 above.

- k = 2: 2 gates, clearly the least (each bit is an OR of two inputs).
- k = 3: the same core reduction and `enck.py` (`--k=3`) give 8 for AND/OR circuits too (core 3, 5, 6, 7:
  3 and 4 gates UNSAT, 5 SAT; fewer than 3 cannot connect the 4 inputs).
- k = 4: 22 is exact for OR gates only (Lean, above); with AND gates the least size is between 19 and 22 (see the updates above).
- Merged L-meta-25446 shows that a Monotone2 circuit with both bit v and its complement as wires, for every
  v, has at least 2^(k+1) − 2k gates; that is 2 more than T(k).
