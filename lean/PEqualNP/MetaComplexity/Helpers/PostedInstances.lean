import PEqualNP.MetaComplexity.Helpers.RepPath
import PEqualNP.MetaComplexity.Helpers.SharedLower

/-!
# Instances cited in public posts, each one call of `RepPath.path`, `shared_lower` or `p6_lower`

Scratch composition (not a unit). Several public posts of this campaign cite Lean refutations of
one-a-side `RepSizeAtMost` statements that were checked only in local, unpublished files: the
opening post of open-goat/pequalnp-proofs#37131 and its follow-ups, a results comment in #33097,
and replies in #33334, #32267, #37892 and #37994. This file restates each cited statement and
proves it from

* the merged helper `RepPath.path` (`Helpers/RepPath.lean`), directly or through `p4_lower`
  below, which is the four-vertex lemma with the statement posted in #37131;
* the fork's `SharedLower.shared_lower` and `SharedLower.p6_lower` (`Helpers/SharedLower.lean`).

Matrix convention, as in each cited post (for the #37892 and #37994 units the desk post did not quote the statement; the index is the posts' stated assumption):
`fun (u : Fin n) (v : Fin m) => (mask : ℕ).testBit (m * u.val + v.val)` (rows `u`, columns `v`,
row-major, `m` = number of columns). The statement for L-meta-9195 is copied verbatim from the
merged `Outside/L_meta_9195.lean`.

Write `r = (forcedL A).card + (forcedR A).card` for the forced count of `RepReads`.
`RepPath.path` and `p4_lower` refute sizes up to `r - 1`; `shared_lower` and `p6_lower` refute
sizes up to `r`. Each instance's forced count is stated as a `forced_*` lemma, split into rows
and columns, because several posts state that split.

Path arguments. `p4_lower A s u u' w' v v' w`: edges `u v`, `u v'`, `u' v`, non-edge `u' v'`, and
zeros `A u w`, `A w' v`. `p6_lower A s a b c x y z`: the induced path `c x a y b z` (edges
`cx, ax, ay, by, bz`; non-edges `cy, az, bx`). A `PW` entry `⟨u, u', w', v, v', w⟩` is a
`p4_lower` pattern.
-/

namespace PEqualNP.MetaComplexity.PostedInstances

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.RepReads PEqualNP.MetaComplexity.SharedLower

/-! ## The four-vertex lemma as posted -/

/-- Backs: #37131 opening post (campaign post 004), statement quoted there verbatim; cited again
in #33334, #32267 and #37892. Not new: it is the merged `RepPath.path` (correction in #37131),
with the two zero hypotheses given as witnesses and the conclusion negated. -/
theorem p4_lower {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) (u u' w' : Fin n) (v v' w : Fin m)
    (h1 : A u v = true) (h2 : A u v' = true) (h3 : A u' v = true) (h4 : A u' v' = false)
    (h5 : A u w = false) (h6 : A w' v = false)
    (hs : s + 1 ≤ (forcedL A).card + (forcedR A).card) : ¬ RepSizeAtMost A s := by
  intro h
  have hp := RepPath.path n m s A u u' v v' h1 h2 h3 h4 ⟨w, h5⟩ ⟨w', h6⟩ h
  unfold forcedL forcedR at hs
  omega

/-! ## Forced counts (rows, columns) -/

theorem forced_23314 :
    (forcedL (fun (u : Fin 4) (v : Fin 6) => (799613 : ℕ).testBit (6 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 6) => (799613 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_21824 :
    (forcedL (fun (u : Fin 4) (v : Fin 6) => (287161 : ℕ).testBit (6 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 6) => (287161 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_21021 :
    (forcedL (fun (u : Fin 4) (v : Fin 5) => (39295 : ℕ).testBit (5 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 5) => (39295 : ℕ).testBit (5 * u.val + v.val))).card = 4 := by
  decide

theorem forced_9195 :
    (forcedL (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val))).card = 5 ∧
    (forcedR (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val))).card = 5 := by
  decide

theorem forced_4x6_7387710 :
    (forcedL (fun (u : Fin 4) (v : Fin 6) => (7387710 : ℕ).testBit (6 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 6) => (7387710 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_23411 :
    (forcedL (fun (u : Fin 4) (v : Fin 6) => (841599 : ℕ).testBit (6 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 6) => (841599 : ℕ).testBit (6 * u.val + v.val))).card = 5 := by
  decide

theorem forced_20470 :
    (forcedL (fun (u : Fin 3) (v : Fin 5) => (1127 : ℕ).testBit (5 * u.val + v.val))).card = 2 ∧
    (forcedR (fun (u : Fin 3) (v : Fin 5) => (1127 : ℕ).testBit (5 * u.val + v.val))).card = 3 := by
  decide

theorem forced_23091 :
    (forcedL (fun (u : Fin 3) (v : Fin 6) => (29681 : ℕ).testBit (6 * u.val + v.val))).card = 3 ∧
    (forcedR (fun (u : Fin 3) (v : Fin 6) => (29681 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_20924 :
    (forcedL (fun (u : Fin 4) (v : Fin 5) => (39902 : ℕ).testBit (5 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 5) => (39902 : ℕ).testBit (5 * u.val + v.val))).card = 5 := by
  decide

/-- The forced rows of L-meta-23761's matrix are `u0, u1, u2` (`u3` is not forced). -/
theorem forced_23761_rows :
    forcedL (fun (u : Fin 4) (v : Fin 6) => (849387 : ℕ).testBit (6 * u.val + v.val)) = {0, 1, 2} := by
  decide

theorem forced_23761 :
    (forcedL (fun (u : Fin 4) (v : Fin 6) => (849387 : ℕ).testBit (6 * u.val + v.val))).card = 3 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 6) => (849387 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_23070 :
    (forcedL (fun (u : Fin 3) (v : Fin 6) => (5107 : ℕ).testBit (6 * u.val + v.val))).card = 2 ∧
    (forcedR (fun (u : Fin 3) (v : Fin 6) => (5107 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_23069 :
    (forcedL (fun (u : Fin 3) (v : Fin 6) => (5054 : ℕ).testBit (6 * u.val + v.val))).card = 3 ∧
    (forcedR (fun (u : Fin 3) (v : Fin 6) => (5054 : ℕ).testBit (6 * u.val + v.val))).card = 6 := by
  decide

theorem forced_23329 :
    (forcedL (fun (u : Fin 4) (v : Fin 6) => (808703 : ℕ).testBit (6 * u.val + v.val))).card = 4 ∧
    (forcedR (fun (u : Fin 4) (v : Fin 6) => (808703 : ℕ).testBit (6 * u.val + v.val))).card = 5 := by
  decide

/-! ## #37131 opening post and #33097: two 4×6 desk steps, via `p4_lower` -/

/-- Backs: #37131 opening post (campaign post 004), "L-meta-23314 (4×6, mask 799613):
`¬ RepSizeAtMost … 9`". Unit: L-meta-23314, whose desk statement is `RepSizeAtMost` of this
matrix at 9 (handed back as `statement_seems_false`). Path: rows `0, 1`, columns `2, 4`; zero of
row `0` at column `1`, zero of column `2` at row `2`. `r = 4 + 6 = 10`. -/
theorem L_meta_23314_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (799613 : ℕ).testBit (6 * u.val + v.val)) 9 :=
  p4_lower _ 9 0 1 2 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by obtain ⟨h1, h2⟩ := forced_23314; omega)

/-- Backs: #37131 opening post (campaign post 004), "L-meta-21824 (4×6, mask 287161):
`¬ RepSizeAtMost … 9`", and #33097 comment 19936537 (campaign post 005, row L-meta-21824, note
(†): "the lemma in #37131 proves the 9-gate negation in Lean (4×6 has 10 vertices)"). Unit:
L-meta-21824, desk statement `RepSizeAtMost` of this matrix at 9. Path: rows `0, 3`, columns
`0, 3`; zero of row `0` at column `1`, zero of column `0` at row `1`. `r = 4 + 6 = 10`. -/
theorem L_meta_21824_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (287161 : ℕ).testBit (6 * u.val + v.val)) 9 :=
  p4_lower _ 9 0 3 1 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by obtain ⟨h1, h2⟩ := forced_21824; omega)

/-! ## #37131 follow-ups: `shared_lower` instances -/

/-- Backs: #37131 comment 19939729 (campaign post 007), "`¬ RepSizeAtMost … 8` for the 4×5 graph
with mask 39295, which is tight (least size 9) and which `p4_lower` cannot reach"; also #37131
comment 19956508 (post 025). Unit: this is the matrix of L-meta-21021 (desk statement
`RepSizeAtMost` of this matrix at 8; least size 9 by SAT in #33097 comment 19932662). Three paths
`⟨u, u', w', v, v', w⟩`; `r = 4 + 4 = 8` (column 4 is not forced), so `p4_lower` reaches only 7. -/
theorem L_meta_21021_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 5) => (39295 : ℕ).testBit (5 * u.val + v.val)) 8 :=
  shared_lower _ 8 [⟨1, 3, 2, 0, 1, 2⟩, ⟨1, 2, 3, 1, 0, 2⟩, ⟨2, 1, 3, 1, 2, 0⟩] (by decide)
    (by decide +kernel) (by obtain ⟨h1, h2⟩ := forced_21021; omega)

/-- Backs: #37131 comment 19939729 (campaign post 007), "the statement of L-meta-9195 (5×5, mask
7387710, `¬ RepSizeAtMost … 10`) follows from one call with three paths"; also #37131 comment
19956508 (post 025). Unit: merged L-meta-9195; the statement below is copied verbatim from
`Outside/L_meta_9195.lean`. `r = 5 + 5 = 10`. -/
theorem L_meta_9195_shared : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun u v : Fin 5 => (7387710 : ℕ).testBit (5 * u.val + v.val)) 10 :=
  shared_lower _ 10 [⟨0, 2, 1, 1, 4, 0⟩, ⟨0, 2, 1, 3, 4, 0⟩, ⟨2, 4, 1, 1, 3, 0⟩] (by decide)
    (by decide +kernel) (by obtain ⟨h1, h2⟩ := forced_9195; omega)

/-- Backs: #37131 comment 19956508 (campaign post 025), "the same file also checks the 9195 mask
read as a 4×6 graph". No unit: mask 7387710 with index `6 u + v` on `Fin 4 × Fin 6`.
`r = 4 + 6 = 10`. -/
theorem rep_4x6_7387710_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (7387710 : ℕ).testBit (6 * u.val + v.val)) 10 :=
  shared_lower _ 10 [⟨0, 2, 1, 1, 2, 0⟩, ⟨0, 3, 1, 2, 1, 0⟩, ⟨2, 0, 1, 1, 0, 2⟩] (by decide)
    (by decide +kernel) (by obtain ⟨h1, h2⟩ := forced_4x6_7387710; omega)

/-! ## Replies in #33334 and #32267, via `p4_lower` -/

/-- Backs: #33334 comment 19933678, "mask 841599 on 4x6 (index 6*u+v) … rows 1 and 2 with
columns 2 and 4 … row 1 and column 2 each contain a zero, and 9 lines are forced (4 rows,
5 columns), so our p4_lower lemma … gives `not RepSizeAtMost ... 8`". Unit: L-meta-23411, desk
statement `RepSizeAtMost` of this matrix at 8. Zero of row `1` at column `1`, zero of column `2`
at row `3`. -/
theorem L_meta_23411_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (841599 : ℕ).testBit (6 * u.val + v.val)) 8 :=
  p4_lower _ 8 1 2 3 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by obtain ⟨h1, h2⟩ := forced_23411; omega)

/-- Backs: #32267 comment 19933693, "the 3x5 mask-1127 graph (index 5*u+v) … rows 0 and 1 with
columns 1 and 2 … row 0 and column 1 each contain a zero, and 5 lines are forced (2 rows,
3 columns), so our p4_lower lemma … proves `not RepSizeAtMost ... 4`". Unit: L-meta-20470, desk
statement `RepSizeAtMost` of this matrix at 4. Zero of row `0` at column `3`, zero of column `1`
at row `2`. -/
theorem L_meta_20470_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 3) (v : Fin 5) => (1127 : ℕ).testBit (5 * u.val + v.val)) 4 :=
  p4_lower _ 4 0 1 2 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by obtain ⟨h1, h2⟩ := forced_20470; omega)

/-! ## Replies in #37892: `p4_lower` twice, `p6_lower` once -/

/-- Backs: #37892 comment 19940637, "L-meta-23091 (3x6, mask 29681, bound 8) … rows 1, 2 and
columns 1, 3 form an induced path, all 9 vertices are forced, and our p4_lower lemma (#37131)
refutes size 8 directly". Unit: L-meta-23091, desk statement `RepSizeAtMost` of this matrix at
8, index `6 * u + v` as assumed in the reply. Zero of row `1` at column `4`, zero of column `1` at
row `0`. -/
theorem L_meta_23091_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 3) (v : Fin 6) => (29681 : ℕ).testBit (6 * u.val + v.val)) 8 :=
  p4_lower _ 8 1 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by obtain ⟨h1, h2⟩ := forced_23091; omega)

/-- Backs: #37892 comment 19940637, "L-meta-20924 (4x5, mask 39902, bound 8) … Rows 0, 2 and
columns 1, 3 give an induced path with all 9 vertices forced, so p4_lower (#37131) gives the
Lean negation". Unit: L-meta-20924, desk statement `RepSizeAtMost` of this matrix at 8, index
`5 * u + v` as assumed in the reply. Zero of row `0` at column `0`, zero of column `1` at row `3`. -/
theorem L_meta_20924_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 5) => (39902 : ℕ).testBit (5 * u.val + v.val)) 8 :=
  p4_lower _ 8 0 2 3 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by obtain ⟨h1, h2⟩ := forced_20924; omega)

/-- Backs: #37892 comment 19940674, "L-meta-23761 (4x6, mask 849387, index 6*u+v, bound 9) … Your
path u0–v3–u2–v2–u1–v4 is an induced path of six vertices, and the forced count is 9 (rows u0,
u1, u2 and all six columns; u3 is not forced). So a new local corollary of our lemmas, for an
induced path of six vertices, gives `¬ RepSizeAtMost … 9` directly". That corollary is the fork's
`p6_lower`. Unit: L-meta-23761, desk statement `RepSizeAtMost` of this matrix at 9. Path
`c x a y b z` = `u0 v3 u2 v2 u1 v4`. -/
theorem L_meta_23761_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (849387 : ℕ).testBit (6 * u.val + v.val)) 9 :=
  p6_lower _ 9 2 1 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by obtain ⟨h1, h2⟩ := forced_23761; omega)

/-! ## Reply in #37994: three rows, via `RepPath.path` directly -/

/-- Backs: #37994 comment 19945422, row L-meta-23070 ("3×6, mask 5107, asked 7", Lean route
`RepPath.path`, path "(0, 1, 2; 1, 4, 2)" as (rows `u, u'` with zero `w'`; columns `v, v'` with
zero `w`)). Unit: L-meta-23070, desk statement `RepSizeAtMost` of this matrix at 7, index
`6 * u + v` (the reply assumes the row-major index). `r = 2 + 6 = 8`. -/
theorem L_meta_23070_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 3) (v : Fin 6) => (5107 : ℕ).testBit (6 * u.val + v.val)) 7 := by
  intro h
  have hp : (forcedL (fun (u : Fin 3) (v : Fin 6) => (5107 : ℕ).testBit (6 * u.val + v.val))).card +
      (forcedR (fun (u : Fin 3) (v : Fin 6) => (5107 : ℕ).testBit (6 * u.val + v.val))).card ≤ 7 :=
    RepPath.path 3 6 7 (fun (u : Fin 3) (v : Fin 6) => (5107 : ℕ).testBit (6 * u.val + v.val)) 0 1 1 4
      (by decide) (by decide) (by decide) (by decide) ⟨2, by decide⟩ ⟨2, by decide⟩ h
  obtain ⟨h1, h2⟩ := forced_23070
  omega

/-- Backs: #37994 comment 19945422, row L-meta-23069 ("3×6, mask 5054, asked 8", Lean route
`RepPath.path`, path "(0, 1, 2; 1, 4, 0)"). Unit: L-meta-23069, desk statement `RepSizeAtMost`
of this matrix at 8, index `6 * u + v`. `r = 3 + 6 = 9`. -/
theorem L_meta_23069_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 3) (v : Fin 6) => (5054 : ℕ).testBit (6 * u.val + v.val)) 8 := by
  intro h
  have hp : (forcedL (fun (u : Fin 3) (v : Fin 6) => (5054 : ℕ).testBit (6 * u.val + v.val))).card +
      (forcedR (fun (u : Fin 3) (v : Fin 6) => (5054 : ℕ).testBit (6 * u.val + v.val))).card ≤ 8 :=
    RepPath.path 3 6 8 (fun (u : Fin 3) (v : Fin 6) => (5054 : ℕ).testBit (6 * u.val + v.val)) 0 1 1 4
      (by decide) (by decide) (by decide) (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ h
  obtain ⟨h1, h2⟩ := forced_23069
  omega

/-- Backs: #37994 comment 19945422, row L-meta-23329 ("4×6, mask 808703, asked 8", Lean route
`RepPath.path`, path "(1, 3, 2; 1, 3, 2)"). Unit: L-meta-23329, desk statement `RepSizeAtMost`
of this matrix at 8, index `6 * u + v`. `r = 4 + 5 = 9`. -/
theorem L_meta_23329_false : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (808703 : ℕ).testBit (6 * u.val + v.val)) 8 := by
  intro h
  have hp : (forcedL (fun (u : Fin 4) (v : Fin 6) => (808703 : ℕ).testBit (6 * u.val + v.val))).card +
      (forcedR (fun (u : Fin 4) (v : Fin 6) => (808703 : ℕ).testBit (6 * u.val + v.val))).card ≤ 8 :=
    RepPath.path 4 6 8 (fun (u : Fin 4) (v : Fin 6) => (808703 : ℕ).testBit (6 * u.val + v.val)) 1 3 1 3
      (by decide) (by decide) (by decide) (by decide) ⟨2, by decide⟩ ⟨2, by decide⟩ h
  obtain ⟨h1, h2⟩ := forced_23329
  omega

end PEqualNP.MetaComplexity.PostedInstances
