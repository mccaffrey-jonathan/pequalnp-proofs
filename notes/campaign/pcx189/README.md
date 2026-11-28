# L-pcx-189 notes: Res(2) refutations of PHP(4,3)

Desk unit L-pcx-189 asks for a Res(2) refutation of PHP(4,3) with at most 50 lines (`π.length`, axiom
lines included). We do not hold the unit. Merged L-pcx-188 rules out 43 lines or fewer. The shortest
known refutations have 51 lines, and three of different shape are known (below). 50 is open.

| File | What |
|---|---|
| `Res2PHP43Z51.lean` | Lean check of a 51-line refutation, stated with the project's `IsResKRefutation`, bound 51 |
| `build_z51.log` | output of `lake env lean` on it (Lean 4.36.0, pinned Mathlib, upstream main 579a57d4c): `propext`, `Classical.choice`, `Quot.sound` |
| `z51.txt` | the same refutation as text (22 axioms, 13 and-intro, 16 cut) |
| `handback51.txt` | a 51-line refutation copied from the L-pcx-189 hand-back on #21642 (not ours; 10 and-intro, 19 cut) |
| `Res2PHP43Handback51.lean`, `build_handback51.log` | our Lean replay of `handback51.txt` in the same form, bound 51; same three axioms |
| `asym51.txt` | a 51-line refutation converted from another fork's Lean file, posted in reply to d/38523 (not ours; 7 and-intro, 22 cut) |
| `check_bound31.py`, `check_bound31.out` | Python checks of the count and the bound below (`python check_bound31.py handback51.txt z51.txt asym51.txt`) |

## A count

The same count as in our 53-line note (d/38523), which called R "X". Delete the lines that the empty
line does not depend on. If only and-intro and cut are used (two premises each), counting premise uses
gives

    lines = 2A − 1 + R,

where A is the number of axiom lines and R is the sum over lines of (number of uses − 1). Each weakening
or and-elim step (one premise) adds one more line. PHP(4,3) is minimally unsatisfiable, so every one of
its 22 clauses must appear and A ≥ 22: lines ≥ 43 + R. A 50-line refutation therefore needs R ≤ 7.

All three 51-line refutations have R = 8, and in each the lines used twice are the four pigeon clauses
and four lines of one kind: a pigeon clause cut against the and-intro of two hole axioms at one hole.
In `handback51.txt` and `z51.txt` these four are

    A0 ∨ A2 ∨ ¬C1&¬D1,   B0 ∨ B2 ∨ ¬C1&¬D1,   C1 ∨ C2 ∨ ¬A0&¬B0,   D1 ∨ D2 ∨ ¬A0&¬B0,

and in `asym51.txt` the last two are C0 ∨ C1 ∨ ¬A2&¬B2 and D0 ∨ D1 ∨ ¬A2&¬B2.

## A bound for one route

Lines 1–31 of `handback51.txt` derive C2 ∨ D2 from 15 axioms in 16 steps. **Any refutation that contains
these 31 lines, derived as they are there (each with its premises inside 1–31), has at least 51 lines.**

- Every 21 of the 22 axioms are satisfiable, so the 7 other axioms must appear as lines outside 1–31.
- Take the lines outside 1–31 that the empty line depends on. Their sources (lines without premises
  among them) are the 7 axioms, and lines of 1–31 or copies of them used as premises. The sources entail
  the empty line, so they are unsatisfiable.
- By a check of all 2^12 assignments, the 7 axioms together with any 6 of lines 1–31 are satisfiable.
  So there are at least 14 sources.
- Joining 14 sources into one line by steps of at most two premises takes at least 13 steps
  (connected graph: edges ≥ nodes − 1).
- Total: 31 + 7 + 13 = 51. Some 7 of lines 1–31 do give an unsatisfiable set, so the count is exactly 51
  for this route.

`check_bound31.py` checks the count for the three proofs, that each of their lines is entailed by its
premises (a semantic check, not a rule check), the satisfiability facts above, and that PHP(4,3) is
minimally unsatisfiable. Python, not Lean.

## Restricted search, no result

A SAT search (PySAT with CaDiCaL) tried to replace every run of k consecutive inferences of
`handback51.txt` by k − 1 inferences that rederive the run's lines used later, for k = 4, 5, 6, 7, 8:
120 runs, all unsatisfiable. It allowed only and-intro and cut with two different premises, at most 7
terms per line, and terms that are a literal or a same-sign pair at one hole (60 terms); k = 5 was also
run with all 288 terms of size at most 2. It also left out lines that contain a literal and its
negation, or a pair term next to one of its literals or their negations. This is a local search, not a
lower bound. Larger searches (for example from the axioms alone) reached their time limits with no
answer.
