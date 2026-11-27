import PEqualNP.MetaComplexity.Helpers.SharedLower

/-!
# Four one-a-side rows of discussion #37994: three refuted with `p6_lower`

Scratch composition (not a unit). Discussion open-goat/pequalnp-proofs#37994 lists, among units
released as `statement_seems_false`, four AND/OR one-a-side rows whose asked bar sits one under the
least size found by SAT search:

| unit | graph | asked | least (SAT, both sides) |
|---|---|---|---|
| L-meta-20989 | 4×5, mask 35005 | 9 | 10 |
| L-meta-21036 | 4×5, mask 40799 | 9 | 10 |
| L-meta-20532 | 3×5, mask 7541 | 8 | 9 |
| L-meta-20407 | 3×4, mask 318 | 7 | 8 |

Matrix convention. The discussion states `A u v = testBit mask (4 u + v)` only for its 4×4
headline graph. For the table rows we use the convention of the sibling units of the same
generator on main, `fun (u : Fin n) (v : Fin m) => (mask : ℕ).testBit (m * u.val + v.val)`
(row-major, `m` = number of columns), e.g. L-meta-20982 and L-meta-20987 (4×5, masks 34295 and
35002), L-meta-20530, L-meta-20534 and L-meta-20535 (3×5, masks 7533, 7548, 7549), L-meta-20416
(3×4, mask 854). This is an assumption about the unreleased statements, not read from them.

In each matrix every row and every column is forced in the sense of `RepReads` (`forcedL`,
`forcedR`), so `r = n + m`, which equals the asked bar `k` in all four rows. `RepPath.path` reaches
`r = k` gates only, so it cannot refute `≤ k`; `SharedLower.p6_lower` reaches `r + 1 = k + 1`.

* L-meta-21036: induced path `c x a y b z` with rows `a, b, c = 2, 1, 3`, columns
  `x, y, z = 0, 1, 3`. So `¬ RepSizeAtMost A 9`, and `repSize ≥ 10`.
* L-meta-20532: rows `2, 0, 1`, columns `1, 2, 4`. So `¬ RepSizeAtMost A 8`, `repSize ≥ 9`.
* L-meta-20407: rows `1, 0, 2`, columns `0, 1, 2`. So `¬ RepSizeAtMost A 7`, `repSize ≥ 8`.
* L-meta-20989: `r = 9` as well, but the matrix has no induced path `c x a y b z` (not even a
  6-cycle), so `p6_lower` does not apply (`no_p6_20989`). Not refuted here.
-/

namespace PEqualNP.MetaComplexity.P6Rows

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.RepReads PEqualNP.MetaComplexity.SharedLower

/-! ## Forced-line counts: every line is forced, `r = n + m = k` -/

theorem r21036 : (forcedL (fun (u : Fin 4) (v : Fin 5) => (40799 : ℕ).testBit (5 * u.val + v.val))).card +
    (forcedR (fun (u : Fin 4) (v : Fin 5) => (40799 : ℕ).testBit (5 * u.val + v.val))).card = 9 := by
  decide

theorem r20532 : (forcedL (fun (u : Fin 3) (v : Fin 5) => (7541 : ℕ).testBit (5 * u.val + v.val))).card +
    (forcedR (fun (u : Fin 3) (v : Fin 5) => (7541 : ℕ).testBit (5 * u.val + v.val))).card = 8 := by
  decide

theorem r20407 : (forcedL (fun (u : Fin 3) (v : Fin 4) => (318 : ℕ).testBit (4 * u.val + v.val))).card +
    (forcedR (fun (u : Fin 3) (v : Fin 4) => (318 : ℕ).testBit (4 * u.val + v.val))).card = 7 := by
  decide

theorem r20989 : (forcedL (fun (u : Fin 4) (v : Fin 5) => (35005 : ℕ).testBit (5 * u.val + v.val))).card +
    (forcedR (fun (u : Fin 4) (v : Fin 5) => (35005 : ℕ).testBit (5 * u.val + v.val))).card = 9 := by
  decide

/-! ## The three refutations, via `p6_lower` (edges `cx, ax, ay, by, bz`; `cy, az, bx` absent) -/

/-- L-meta-21036 (4×5, mask 40799): no AND/OR circuit of at most 9 gates. Path: rows
`a, b, c = 2, 1, 3`, columns `x, y, z = 0, 1, 3`. -/
theorem L_meta_21036_false :
    ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40799 : ℕ).testBit (5 * u.val + v.val)) 9 :=
  p6_lower _ 9 2 1 3 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [r21036])

/-- L-meta-20532 (3×5, mask 7541): no AND/OR circuit of at most 8 gates. Path: rows
`a, b, c = 2, 0, 1`, columns `x, y, z = 1, 2, 4`. -/
theorem L_meta_20532_false :
    ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 5) => (7541 : ℕ).testBit (5 * u.val + v.val)) 8 :=
  p6_lower _ 8 2 0 1 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [r20532])

/-- L-meta-20407 (3×4, mask 318): no AND/OR circuit of at most 7 gates. Path: rows
`a, b, c = 1, 0, 2`, columns `x, y, z = 0, 1, 2`. -/
theorem L_meta_20407_false :
    ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 4) => (318 : ℕ).testBit (4 * u.val + v.val)) 7 :=
  p6_lower _ 7 1 0 2 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [r20407])

/-! ## The same, as lower bounds on every size -/

theorem rep_lower_of_not {n m : ℕ} {A : Fin n → Fin m → Bool} {k s : ℕ}
    (hk : ¬ RepSizeAtMost A k) (h : RepSizeAtMost A s) : k + 1 ≤ s := by
  by_contra hs
  obtain ⟨C, hC, hsz, hR⟩ := h
  exact hk ⟨C, hC, by omega, hR⟩

theorem L_meta_21036_lower : ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40799 : ℕ).testBit (5 * u.val + v.val)) s → 10 ≤ s :=
  fun _ h => rep_lower_of_not L_meta_21036_false h

theorem L_meta_20532_lower : ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 5) => (7541 : ℕ).testBit (5 * u.val + v.val)) s → 9 ≤ s :=
  fun _ h => rep_lower_of_not L_meta_20532_false h

theorem L_meta_20407_lower : ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 4) => (318 : ℕ).testBit (4 * u.val + v.val)) s → 8 ≤ s :=
  fun _ h => rep_lower_of_not L_meta_20407_false h

/-! ## L-meta-20989: `p6_lower` does not apply -/

/-- The 4×5 matrix of mask 35005 has no induced path `c x a y b z` of the shape `p6_lower` needs
(nor a 6-cycle): rows `{0, 2, 3, 4}`, `{0, 2}`, `{1}`, `{0}`, where row 2 and column 1 form an
isolated edge and the other neighbourhoods are nested. -/
theorem no_p6_20989 : ∀ (a b c : Fin 4) (x y z : Fin 5),
    let A := fun (u : Fin 4) (v : Fin 5) => (35005 : ℕ).testBit (5 * u.val + v.val)
    ¬ (A c x = true ∧ A a x = true ∧ A a y = true ∧ A b y = true ∧ A b z = true ∧
      A c y = false ∧ A a z = false ∧ A b x = false) := by
  decide

end PEqualNP.MetaComplexity.P6Rows
