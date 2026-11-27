import PEqualNP.MetaComplexity.Helpers.RepReads

/-!
# Forced reads plus two: one shared subformula, and an induced six-vertex path

Helper module. Every bound here is linear in the number of vertices.

Write `r = (forcedL A).card + (forcedR A).card` for the forced vertices of `RepReads`
(discussion open-goat/pequalnp-proofs#33120). The project already has, and this module does not restate:

* `RepReads.reads_le`: `RepSizeAtMost A s` gives `r ≤ s + 1` (forced reads).
* `RepPath.path`: a four-vertex induced path `u'`-`v`-`u`-`v'` with a zero in row `u` and in
  column `v` gives `r ≤ s`, one gate more.
* L-meta-25472 (merged, Outside): under its separation hypotheses, a table with
  `RepSizeAtMost A (n + m - 1)` has a special form, so the other tables need `n + m` gates.

New here, one gate more than `RepPath.path` (so `repSize ≥ r + 1`):

* `shared_form`: a circuit of AND and OR gates of fan-in at most two that represents `A` with at
  most `r` gates computes a formula `fill T Φ0`, where `Φ0` is read-once with holes, `T` is
  read-once and the two have disjoint leaves. This is the backward walk of `RepReads` with one
  sharing allowed.
* `shared_P4`: in that form, every induced path `u'`-`v`-`u`-`v'` (with a zero in row `u` and in
  column `v`) meets the leaves of `T` in exactly `u` or exactly `v`. The proof is a closure of
  value patterns on the nine inputs of the two rows and two columns: 142 closed sets (one per
  read-once pattern of `T` and set of shared lines), checked by `decide`. The 44 read-once
  patterns (`roPat`) are the case analysis of our earlier proof of the four-vertex lemma; that
  lemma is `RepPath.path` and is not restated here.
* `shared_lower`: if no set of lines meets those conditions for a given list of paths at once,
  then `¬ RepSizeAtMost A s` for every `s ≤ r`.
* `p6_lower`: the local certificate. An induced path `c`-`x`-`a`-`y`-`b`-`z` on three rows and
  three columns (a 6-cycle also qualifies) gives `¬ RepSizeAtMost A s` for every `s ≤ r`.

Scope. These are general lemmas of the form `r + 1`, so at most `n + m + 1`: one gate over
`RepPath.path`, and one over L-meta-25472's `n + m` where its separation hypotheses hold. They
set no new level for any family. The project's merged bounds for explicit families are higher:
the crown has `repSize ≥ 3 n` (L-meta-18163, `n ≥ 5`) and `≥ 3 n + 1` (L-meta-18487, `n ≥ 7`),
with an upper bound of `3 N + O(sqrt N)` (L-meta-18427), and other families reach about `5 n / 2`
(L-meta-7147, L-meta-8177, L-meta-17365). Only bounds above about `4 N` would give circuit lower
bounds through `BridgeSharp`; the window `[2 N, 4 N]` is Jukna's Research Problem 1.38.
-/

namespace PEqualNP.MetaComplexity.SharedLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Represents RepReads

/-! ## Formulas over wires, and the walk back from the output -/

/-- A formula: a wire, a constant, or an AND (`true`) or OR (`false`) of two formulas. -/
inductive Fm where
  | lf (i : ℕ)
  | cst (b : Bool)
  | hole
  | nd (t : Bool) (a b : Fm)

/-- The value of a formula on a list of wires (a hole reads `false`). -/
def ev : Fm → List Bool → Bool
  | Fm.lf i, w => w.getD i false
  | Fm.cst b, _ => b
  | Fm.hole, _ => false
  | Fm.nd t a b, w => if t then ev a w && ev b w else ev a w || ev b w

/-- The leaves, with repetitions. -/
def lv : Fm → List ℕ
  | Fm.lf i => [i]
  | Fm.cst _ => []
  | Fm.hole => []
  | Fm.nd _ a b => lv a ++ lv b

/-- Replace the leaf `k` by `r`. -/
def sb (k : ℕ) (r : Fm) : Fm → Fm
  | Fm.lf i => if i = k then r else Fm.lf i
  | Fm.cst b => Fm.cst b
  | Fm.hole => Fm.hole
  | Fm.nd t a b => Fm.nd t (sb k r a) (sb k r b)

def isAnd : GateOp → Bool
  | GateOp.and => true
  | _ => false

/-- The formula of one gate over its input wires. -/
def gf (g : Gate) : Fm :=
  match g.inputs with
  | [] => Fm.cst (g.op.eval [])
  | [a] => Fm.nd (isAnd g.op) (Fm.lf a) (Fm.lf a)
  | a :: b :: _ => Fm.nd (isAnd g.op) (Fm.lf a) (Fm.lf b)

theorem gf_eval (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (hl : g.inputs.length ≤ 2) (w : List Bool) :
    ev (gf g) w = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only at hop hl ⊢
  match ins, hl with
  | [], _ => rfl
  | [a], _ => rcases hop with rfl | rfl <;> simp [gf, ev, isAnd, GateOp.eval]
  | [a, b], _ => rcases hop with rfl | rfl <;> simp [gf, ev, isAnd, GateOp.eval]
  | _ :: _ :: _ :: _, hl => simp at hl

theorem gf_lv (g : Gate) (hl : g.inputs.length ≤ 2) :
    (lv (gf g)).toFinset.card ≤ 2 ∧ ((lv (gf g)).Nodup ∨ (lv (gf g)).toFinset.card ≤ 1) := by
  obtain ⟨op, ins⟩ := g
  simp only at hl ⊢
  match ins, hl with
  | [], _ => simp [gf, lv]
  | [a], _ => simp [gf, lv]
  | [a, b], _ =>
    by_cases h : a = b
    · subst h; simp [gf, lv]
    · simp [gf, lv, h]
  | _ :: _ :: _ :: _, hl => simp at hl

theorem ev_sb (r : Fm) (W : List Bool) : ∀ Φ : Fm,
    ev Φ (W ++ [ev r W]) = ev (sb W.length r Φ) W := by
  intro Φ
  induction Φ with
  | lf i =>
    simp only [sb]
    split_ifs with h
    · rw [ev, getD_snoc, ite_eq_left h]
    · rw [ev, ev, getD_snoc, ite_eq_right h]
  | cst b => rfl
  | hole => rfl
  | nd t a b iha ihb => simp only [sb, ev, iha, ihb]

theorem sb_id (k : ℕ) (r : Fm) : ∀ Φ : Fm, k ∉ lv Φ → sb k r Φ = Φ := by
  intro Φ
  induction Φ with
  | lf i =>
    intro h
    have : i ≠ k := fun e => h (by simp [lv, e])
    simp [sb, this]
  | cst b => intro _; rfl
  | hole => intro _; rfl
  | nd t a b iha ihb =>
    intro h
    simp only [lv, List.mem_append, not_or] at h
    simp [sb, iha h.1, ihb h.2]

theorem mem_sb (k : ℕ) (r : Fm) (i : ℕ) : ∀ Φ : Fm, i ∈ lv (sb k r Φ) →
    (i ∈ lv Φ ∧ i ≠ k) ∨ (i ∈ lv r ∧ k ∈ lv Φ) := by
  intro Φ
  induction Φ with
  | lf j =>
    intro h
    by_cases hj : j = k
    · subst hj
      simp only [sb, ite_true] at h
      exact Or.inr ⟨h, by simp [lv]⟩
    · simp only [sb, hj, ite_false, lv, List.mem_singleton] at h
      subst h
      exact Or.inl ⟨by simp [lv], hj⟩
  | cst b => intro h; simp [sb, lv] at h
  | hole => intro h; simp [sb, lv] at h
  | nd t a b iha ihb =>
    intro h
    simp only [sb, lv, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases iha h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
    · rcases ihb h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩

theorem nodup_sb (k : ℕ) (r : Fm) (hr : (lv r).Nodup) : ∀ Φ : Fm, (lv Φ).Nodup →
    (∀ i ∈ lv r, i ∈ lv Φ → i = k) → (lv (sb k r Φ)).Nodup := by
  intro Φ
  induction Φ with
  | lf j =>
    intro _ _
    by_cases hj : j = k
    · simp only [sb, hj, ite_true]; exact hr
    · simp [sb, hj, lv]
  | cst b => intro _ _; simp [sb, lv]
  | hole => intro _ _; simp [sb, lv]
  | nd t a b iha ihb =>
    intro hnd hrk
    simp only [lv] at hnd hrk
    rw [List.nodup_append] at hnd
    obtain ⟨ha, hb, hab⟩ := hnd
    simp only [sb, lv]
    rw [List.nodup_append]
    refine ⟨iha ha (fun i hi hi' => hrk i hi (List.mem_append_left _ hi')),
      ihb hb (fun i hi hi' => hrk i hi (List.mem_append_right _ hi')), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases mem_sb k r x a hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_sb k r x b hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hab x h1 x h3 rfl
    · exact h2 (hrk x h3 (List.mem_append_left _ h1))
    · exact h4 (hrk x h1 (List.mem_append_right _ h3))
    · exact hab k h2 k h4 rfl


theorem ev_congr (x y : List Bool) : ∀ Φ : Fm,
    (∀ i ∈ lv Φ, x.getD i false = y.getD i false) → ev Φ x = ev Φ y := by
  intro Φ
  induction Φ with
  | lf i => intro h; exact h i (by simp [lv])
  | cst b => intro _; rfl
  | hole => intro _; rfl
  | nd t a b iha ihb =>
    intro h
    simp only [lv, List.mem_append] at h
    simp only [ev, iha (fun i hi => h i (Or.inl hi)), ihb (fun i hi => h i (Or.inr hi))]

/-! ## Inputs -/

/-- The input on `N` wires with wires `r` and `c` on (an index `N` or more turns nothing on). -/
def ptl (N r c : ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) = r ∨ (i : ℕ) = c)

theorem ptl_getD (N r c i : ℕ) : (ptl N r c).getD i false = decide (i < N ∧ (i = r ∨ i = c)) := by
  unfold ptl
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem ptl_length (N r c : ℕ) : (ptl N r c).length = N := by simp [ptl]

theorem oneEach_ptl {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = ptl (n + m) u (n + v) := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, ptl]
  · intro i h1 h2
    simp only [oneEach, ptl, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, decide_eq_decide]
      omega

/-! ## Value patterns on two rows and two columns -/

def rw3 (a0 a1 z : ℕ) : ℕ → ℕ
  | 0 => a0
  | 1 => a1
  | _ => z

theorem rw3_0 (a0 a1 z : ℕ) : rw3 a0 a1 z 0 = a0 := rfl
theorem rw3_1 (a0 a1 z : ℕ) : rw3 a0 a1 z 1 = a1 := rfl
theorem rw3_2 (a0 a1 z : ℕ) : rw3 a0 a1 z 2 = z := rfl

/-- The pattern of a formula: bit `3 a + c` is its value with row `a` and column `c` on
(`2` meaning none), given the patterns `q` of the leaves. -/
def pr (q : ℕ → ℕ) : Fm → ℕ
  | Fm.lf i => q i
  | Fm.cst b => if b then 511 else 0
  | Fm.hole => 0
  | Fm.nd t a b => if t then pr q a &&& pr q b else pr q a ||| pr q b

theorem bits511 : ∀ a < 3, ∀ c < 3, Nat.testBit 511 (3 * a + c) = true := by decide

theorem pr_bit (P : ℕ → ℕ → List Bool) (q : ℕ → ℕ)
    (hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false) :
    ∀ Φ : Fm, ∀ a c, a < 3 → c < 3 → (pr q Φ).testBit (3 * a + c) = ev Φ (P a c) := by
  intro Φ
  induction Φ with
  | lf i => intro a c ha hc; exact hq i a c ha hc
  | cst b =>
    intro a c ha hc
    cases b
    · simp [pr, ev]
    · simp only [pr, ev, ite_true]; exact bits511 a ha c hc
  | hole => intro a c _ _; simp [pr, ev]
  | nd t x y ihx ihy =>
    intro a c ha hc
    cases t
    · simp only [pr, ev, Bool.false_eq_true, ite_false, Nat.testBit_or, ihx a c ha hc,
        ihy a c ha hc]
    · simp only [pr, ev, ite_true, Nat.testBit_and, ihx a c ha hc, ihy a c ha hc]

/-- The pattern depends on row `a0`. -/
def dR (a0 p : ℕ) : Bool := (List.range 3).any fun c => p.testBit (3 * a0 + c) != p.testBit (3 * 2 + c)

/-- The pattern depends on column `c0`. -/
def dC (c0 p : ℕ) : Bool := (List.range 3).any fun a => p.testBit (3 * a + c0) != p.testBit (3 * a + 2)

/-- No row and no column on which both patterns depend. -/
def indep (p q : ℕ) : Bool :=
  !(dR 0 p && dR 0 q) && !(dR 1 p && dR 1 q) && !(dC 0 p && dC 0 q) && !(dC 1 p && dC 1 q)

theorem dR_mem (P : ℕ → ℕ → List Bool) (q : ℕ → ℕ)
    (hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false)
    (a0 X : ℕ) (ha0 : a0 < 3)
    (hX : ∀ c < 3, ∀ i, i ≠ X → (P a0 c).getD i false = (P 2 c).getD i false)
    (Φ : Fm) (h : dR a0 (pr q Φ) = true) : X ∈ lv Φ := by
  by_contra hn
  obtain ⟨c, hc, hne⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at hc
  rw [pr_bit P q hq Φ a0 c ha0 hc, pr_bit P q hq Φ 2 c (by omega) hc,
    ev_congr _ _ Φ (fun i hi => hX c hc i (fun e => hn (e ▸ hi)))] at hne
  simp at hne

theorem dC_mem (P : ℕ → ℕ → List Bool) (q : ℕ → ℕ)
    (hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false)
    (c0 X : ℕ) (hc0 : c0 < 3)
    (hX : ∀ a < 3, ∀ i, i ≠ X → (P a c0).getD i false = (P a 2).getD i false)
    (Φ : Fm) (h : dC c0 (pr q Φ) = true) : X ∈ lv Φ := by
  by_contra hn
  obtain ⟨a, ha, hne⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at ha
  rw [pr_bit P q hq Φ a c0 ha hc0, pr_bit P q hq Φ a 2 ha (by omega),
    ev_congr _ _ Φ (fun i hi => hX a ha i (fun e => hn (e ▸ hi)))] at hne
  simp at hne

/-- The 44 patterns of read-once formulas on two rows and two columns. -/
def roPat : List ℕ := [0, 1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 18, 23, 24, 27, 31, 56, 57, 58, 59, 63,
  73, 75, 79, 89, 91, 95, 121, 123, 127, 146, 147, 151, 154, 155, 159, 186, 187, 191, 219, 223,
  251, 255, 511]

theorem roPat_closed : ∀ p ∈ roPat, ∀ p' ∈ roPat, indep p p' = true →
    (p &&& p') ∈ roPat ∧ (p ||| p') ∈ roPat := by decide +kernel

/-- The path pattern: ones at row 0 column 0, row 0 column 1, row 1 column 0, zeros elsewhere. -/
def isPath (p : ℕ) : Bool :=
  p.testBit 0 && p.testBit 1 && !p.testBit 2 && p.testBit 3 && !p.testBit 4 && !p.testBit 5 &&
    !p.testBit 6 && !p.testBit 7 && !p.testBit 8

theorem roPat_noPath : ∀ p ∈ roPat, isPath p = false := by decide +kernel

theorem ro_roPat (P : ℕ → ℕ → List Bool) (q : ℕ → ℕ)
    (hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false)
    (hleaf : ∀ i, q i ∈ roPat) (XR XC : ℕ → ℕ)
    (hXR : ∀ a0 < 2, ∀ c < 3, ∀ i, i ≠ XR a0 → (P a0 c).getD i false = (P 2 c).getD i false)
    (hXC : ∀ c0 < 2, ∀ a < 3, ∀ i, i ≠ XC c0 → (P a c0).getD i false = (P a 2).getD i false) :
    ∀ Φ : Fm, (lv Φ).Nodup → pr q Φ ∈ roPat := by
  intro Φ
  induction Φ with
  | lf i => intro _; exact hleaf i
  | cst b => intro _; cases b <;> simp [pr, roPat]
  | hole => intro _; simp [pr, roPat]
  | nd t x y ihx ihy =>
    intro hnd
    simp only [lv] at hnd
    rw [List.nodup_append] at hnd
    obtain ⟨hx, hy, hxy⟩ := hnd
    have gx := ihx hx
    have gy := ihy hy
    have fR : ∀ a0 < 2, dR a0 (pr q x) = true → dR a0 (pr q y) = true → False :=
      fun a0 ha h1 h2 => hxy _ (dR_mem P q hq a0 (XR a0) (by omega) (hXR a0 ha) x h1) _
        (dR_mem P q hq a0 (XR a0) (by omega) (hXR a0 ha) y h2) rfl
    have fC : ∀ c0 < 2, dC c0 (pr q x) = true → dC c0 (pr q y) = true → False :=
      fun c0 hc h1 h2 => hxy _ (dC_mem P q hq c0 (XC c0) (by omega) (hXC c0 hc) x h1) _
        (dC_mem P q hq c0 (XC c0) (by omega) (hXC c0 hc) y h2) rfl
    have hi : indep (pr q x) (pr q y) = true := by
      have e1 : (dR 0 (pr q x) && dR 0 (pr q y)) = false := by
        cases h1 : dR 0 (pr q x) <;> cases h2 : dR 0 (pr q y) <;> simp
        exact fR 0 (by omega) h1 h2
      have e2 : (dR 1 (pr q x) && dR 1 (pr q y)) = false := by
        cases h1 : dR 1 (pr q x) <;> cases h2 : dR 1 (pr q y) <;> simp
        exact fR 1 (by omega) h1 h2
      have e3 : (dC 0 (pr q x) && dC 0 (pr q y)) = false := by
        cases h1 : dC 0 (pr q x) <;> cases h2 : dC 0 (pr q y) <;> simp
        exact fC 0 (by omega) h1 h2
      have e4 : (dC 1 (pr q x) && dC 1 (pr q y)) = false := by
        cases h1 : dC 1 (pr q x) <;> cases h2 : dC 1 (pr q y) <;> simp
        exact fC 1 (by omega) h1 h2
      simp only [indep, e1, e2, e3, e4, Bool.not_false, Bool.and_self]
    have := roPat_closed _ gx _ gy hi
    cases t
    · simpa [pr] using this.2
    · simpa [pr] using this.1

/-! ## The leaf patterns of two rows and two columns -/

/-- The pattern of wire `i`: row wires `r0`, `r1`, column wires `c0`, `c1`. -/
def lp (r0 r1 c0 c1 i : ℕ) : ℕ :=
  if i = r0 then 7 else if i = r1 then 56 else if i = c0 then 73 else if i = c1 then 146 else 0

theorem lp_roPat (r0 r1 c0 c1 i : ℕ) : lp r0 r1 c0 c1 i ∈ roPat := by
  unfold lp; split_ifs <;> decide

theorem tb : ∀ a < 3, ∀ c < 3, Nat.testBit 7 (3 * a + c) = decide (a = 0) ∧
    Nat.testBit 56 (3 * a + c) = decide (a = 1) ∧ Nat.testBit 73 (3 * a + c) = decide (c = 0) ∧
    Nat.testBit 146 (3 * a + c) = decide (c = 1) ∧ Nat.testBit 0 (3 * a + c) = false := by
  decide

theorem lp_bit (N r0 r1 c0 c1 : ℕ) (h0 : r0 < N) (h1 : r1 < N) (h2 : c0 < N) (h3 : c1 < N)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ c0) (h03 : r0 ≠ c1) (h12 : r1 ≠ c0) (h13 : r1 ≠ c1)
    (h23 : c0 ≠ c1) (i a c : ℕ) (ha : a < 3) (hc : c < 3) :
    (lp r0 r1 c0 c1 i).testBit (3 * a + c) =
      (ptl N (rw3 r0 r1 N a) (rw3 c0 c1 N c)).getD i false := by
  obtain ⟨e7, e56, e73, e146, e0⟩ := tb a ha c hc
  rw [ptl_getD]
  unfold lp
  split_ifs with H1 H2 H3 H4
  · rw [e7, decide_eq_decide]; subst H1
    interval_cases a <;> interval_cases c <;>
      simp only [rw3_0, rw3_1, rw3_2, true_or, and_true, true_iff] <;> omega
  · rw [e56, decide_eq_decide]; subst H2
    interval_cases a <;> interval_cases c <;>
      simp only [rw3_0, rw3_1, rw3_2, true_or, and_true, true_iff] <;> omega
  · rw [e73, decide_eq_decide]; subst H3
    interval_cases a <;> interval_cases c <;>
      simp only [rw3_0, rw3_1, rw3_2, or_true, and_true, true_iff] <;> omega
  · rw [e146, decide_eq_decide]; subst H4
    interval_cases a <;> interval_cases c <;>
      simp only [rw3_0, rw3_1, rw3_2, or_true, and_true, true_iff] <;> omega
  · rw [e0, eq_comm, decide_eq_false_iff_not]
    interval_cases a <;> interval_cases c <;>
      simp only [rw3_0, rw3_1, rw3_2] <;> omega

/-! ## The bound -/

/-- A circuit that represents `A` reads every forced vertex: they are leaves of any formula that
agrees with it. -/
theorem forced_sub {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (hC : Monotone2 C)
    (hR : Represents A C) (Ψ : Fm)
    (hΨ : ∀ x : List Bool, x.length = n + m → ev Ψ x = C.eval x) :
    (forcedL A).card + (forcedR A).card ≤ (lv Ψ).toFinset.card := by
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hmono : ∀ r c r' c', (∀ i, i < n + m → (i = r ∨ i = c) → (i = r' ∨ i = c')) →
      C.eval (ptl (n + m) r c) = true → C.eval (ptl (n + m) r' c') = true := by
    intro r c r' c' h
    have hev : ∀ x, C.eval x = (wiresFrom C.gates x).getD C.output false := fun x => rfl
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [ptl_length]) (fun i => ?_) C.output
    rw [ptl_getD, ptl_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, h i a b⟩
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ lv Ψ := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e : ev Ψ (ptl (n + m) u (n + v)) = ev Ψ (ptl (n + m) (n + m) (n + v)) :=
      ev_congr _ _ Ψ (fun i hi => by
        have : i ≠ u := fun e => hw (e ▸ hi)
        rw [ptl_getD, ptl_getD, decide_eq_decide]; omega)
    rw [hΨ _ (ptl_length _ _ _), hΨ _ (ptl_length _ _ _), ← oneEach_ptl, hR, h1] at e
    have := hmono _ _ u' (n + v) (fun i _ h => by omega) e.symm
    rw [← oneEach_ptl, hR, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ lv Ψ := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e : ev Ψ (ptl (n + m) u (n + v)) = ev Ψ (ptl (n + m) u (n + m)) :=
      ev_congr _ _ Ψ (fun i hi => by
        have : i ≠ n + v := fun e => hw (e ▸ hi)
        rw [ptl_getD, ptl_getD, decide_eq_decide]; omega)
    rw [hΨ _ (ptl_length _ _ _), hΨ _ (ptl_length _ _ _), ← oneEach_ptl, hR, h1] at e
    have := hmono _ _ u (n + w) (fun i _ h => by omega) e.symm
    rw [← oneEach_ptl, hR, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ (lv Ψ).toFinset := by
    intro i hi
    rw [List.mem_toFinset]
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  exact hcc


/-! ## Holes, and formulas with one shared subformula -/

/-- The formula has a hole. -/
def hh : Fm → Bool
  | Fm.lf _ => false
  | Fm.cst _ => false
  | Fm.hole => true
  | Fm.nd _ a b => hh a || hh b

/-- Put `T` in every hole. -/
def fill (T : Fm) : Fm → Fm
  | Fm.lf i => Fm.lf i
  | Fm.cst b => Fm.cst b
  | Fm.hole => T
  | Fm.nd t a b => Fm.nd t (fill T a) (fill T b)

theorem hh_gf (g : Gate) : hh (gf g) = false := by
  unfold gf; split <;> rfl

theorem gf_shape (g : Gate) :
    (∃ c, gf g = Fm.cst c) ∨ ∃ t a b, gf g = Fm.nd t (Fm.lf a) (Fm.lf b) := by
  unfold gf
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inr ⟨_, _, _, rfl⟩

theorem hh_sb (k : ℕ) (r : Fm) (hr : hh r = false) : ∀ Φ : Fm, hh (sb k r Φ) = hh Φ := by
  intro Φ
  induction Φ with
  | lf i => simp only [sb]; split_ifs <;> simp [hh, hr]
  | cst b => rfl
  | hole => rfl
  | nd t a b iha ihb => simp [sb, hh, iha, ihb]

theorem fill_hf (T : Fm) : ∀ Φ : Fm, hh Φ = false → fill T Φ = Φ := by
  intro Φ
  induction Φ with
  | lf i => intro _; rfl
  | cst b => intro _; rfl
  | hole => intro h; simp [hh] at h
  | nd t a b iha ihb =>
    intro h
    simp only [hh, Bool.or_eq_false_iff] at h
    simp [fill, iha h.1, ihb h.2]

theorem hh_fill (T : Fm) (hT : hh T = false) : ∀ Φ : Fm, hh (fill T Φ) = false := by
  intro Φ
  induction Φ with
  | lf i => rfl
  | cst b => rfl
  | hole => exact hT
  | nd t a b iha ihb => simp [fill, hh, iha, ihb]

theorem sb_fill (k : ℕ) (r T : Fm) (hr : hh r = false) :
    ∀ Φ0 : Fm, sb k r (fill T Φ0) = fill (sb k r T) (sb k r Φ0) := by
  intro Φ0
  induction Φ0 with
  | lf i =>
    simp only [fill, sb]
    split_ifs
    · exact (fill_hf _ r hr).symm
    · rfl
  | cst b => rfl
  | hole => rfl
  | nd t a b iha ihb => simp [fill, sb, iha, ihb]

theorem fill_sbx (k : ℕ) (r T : Fm) (hk : k ∉ lv T) :
    ∀ Φ : Fm, fill T (sb k r Φ) = sb k (fill T r) (fill T Φ) := by
  intro Φ
  induction Φ with
  | lf i => simp only [sb, fill]; split_ifs <;> rfl
  | cst b => rfl
  | hole => exact (sb_id k _ T hk).symm
  | nd t a b iha ihb => simp [sb, fill, iha, ihb]

theorem fill_pk (a : ℕ) : ∀ Φ : Fm, hh Φ = false → fill (Fm.lf a) (sb a Fm.hole Φ) = Φ := by
  intro Φ
  induction Φ with
  | lf i =>
    intro _
    simp only [sb]
    split_ifs with h
    · subst h; rfl
    · rfl
  | cst b => intro _; rfl
  | hole => intro h; simp [hh] at h
  | nd t x y ihx ihy =>
    intro h
    simp only [hh, Bool.or_eq_false_iff] at h
    simp [sb, fill, ihx h.1, ihy h.2]

theorem fill_sbh (k : ℕ) (R T : Fm) :
    ∀ Φ : Fm, hh Φ = false → fill T (sb k R Φ) = sb k (fill T R) Φ := by
  intro Φ
  induction Φ with
  | lf i => intro _; simp only [sb]; split_ifs <;> rfl
  | cst b => intro _; rfl
  | hole => intro h; simp [hh] at h
  | nd t x y ihx ihy =>
    intro h
    simp only [hh, Bool.or_eq_false_iff] at h
    simp [sb, fill, ihx h.1, ihy h.2]

theorem mem_fill (T : Fm) (i : ℕ) :
    ∀ Φ : Fm, i ∈ lv (fill T Φ) → i ∈ lv Φ ∨ (hh Φ = true ∧ i ∈ lv T) := by
  intro Φ
  induction Φ with
  | lf j => intro h; left; simpa [fill, lv] using h
  | cst b => intro h; simp [fill, lv] at h
  | hole => intro h; exact Or.inr ⟨rfl, h⟩
  | nd t x y ihx ihy =>
    intro h
    simp only [fill, lv, List.mem_append] at h
    rcases h with h | h
    · rcases ihx h with h1 | ⟨h1, h2⟩
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inr ⟨by simp [hh, h1], h2⟩
    · rcases ihy h with h1 | ⟨h1, h2⟩
      · exact Or.inl (List.mem_append_right _ h1)
      · exact Or.inr ⟨by simp [hh, h1], h2⟩

theorem mem_sb_r (k : ℕ) (r : Fm) (i : ℕ) (hi : i ∈ lv r) :
    ∀ Φ : Fm, k ∈ lv Φ → i ∈ lv (sb k r Φ) := by
  intro Φ
  induction Φ with
  | lf j =>
    intro h
    simp only [lv, List.mem_singleton] at h
    subst h
    simpa [sb] using hi
  | cst b => intro h; simp [lv] at h
  | hole => intro h; simp [lv] at h
  | nd t x y ihx ihy =>
    intro h
    simp only [lv, List.mem_append] at h
    simp only [sb, lv, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ihx h)
    · exact Or.inr (ihy h)

theorem sub_sb (k : ℕ) (r Φ : Fm) :
    (lv (sb k r Φ)).toFinset ⊆ (lv Φ).toFinset.erase k ∪ (lv r).toFinset := by
  intro i hi
  rw [List.mem_toFinset] at hi
  rcases mem_sb k r i Φ hi with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h2, List.mem_toFinset.2 h1⟩)
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 h1)

theorem card_sb_le (k : ℕ) (r Φ : Fm) (hr2 : (lv r).toFinset.card ≤ 2) :
    (lv (sb k r Φ)).toFinset.card ≤ (lv Φ).toFinset.card + 1 := by
  by_cases hk : k ∈ lv Φ
  · have hc1 := Finset.card_le_card (sub_sb k r Φ)
    have hc2 := Finset.card_union_le ((lv Φ).toFinset.erase k) (lv r).toFinset
    have hc3 := Finset.card_erase_of_mem (List.mem_toFinset.2 hk)
    have hc4 : 0 < (lv Φ).toFinset.card := Finset.card_pos.2 ⟨k, List.mem_toFinset.2 hk⟩
    omega
  · rw [sb_id k r Φ hk]; omega

theorem card_fill_le (X Y : Fm) :
    (lv (fill X Y)).toFinset.card ≤ ((lv X).toFinset ∪ (lv Y).toFinset).card := by
  apply Finset.card_le_card
  intro i hi
  rw [List.mem_toFinset] at hi
  rcases mem_fill X i Y hi with h | ⟨_, h⟩
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 h)
  · exact Finset.mem_union_left _ (List.mem_toFinset.2 h)

/-- Substituting into one of two leaf-disjoint read-once formulas: either the result is still
read-once and disjoint from the other, or the two together lose a leaf. -/
theorem stepX (k : ℕ) (r X Y : Fm) (hr2 : (lv r).toFinset.card ≤ 2)
    (hrs : (lv r).Nodup ∨ (lv r).toFinset.card ≤ 1) (hX : (lv X).Nodup)
    (hXY : ∀ i ∈ lv X, i ∉ lv Y) (hk : k ∈ lv X) :
    ((lv (sb k r X)).Nodup ∧ (∀ i ∈ lv (sb k r X), i ∉ lv Y) ∧
      (lv (sb k r X)).toFinset.card ≤ (lv X).toFinset.card + 1) ∨
    ((lv (sb k r X)).toFinset ∪ (lv Y).toFinset).card ≤
      (lv X).toFinset.card + (lv Y).toFinset.card := by
  have hc1 := Finset.card_le_card (sub_sb k r X)
  have hc2 := Finset.card_union_add_card_inter ((lv X).toFinset.erase k) (lv r).toFinset
  have hc3 := Finset.card_erase_of_mem (List.mem_toFinset.2 hk)
  have hU := Finset.card_union_add_card_inter (lv (sb k r X)).toFinset (lv Y).toFinset
  have hc4 : 0 < (lv X).toFinset.card := Finset.card_pos.2 ⟨k, List.mem_toFinset.2 hk⟩
  by_cases hg : (lv r).Nodup ∧ (∀ i ∈ lv r, i ∈ lv X → i = k) ∧ (∀ i ∈ lv r, i ∉ lv Y)
  · left
    refine ⟨nodup_sb k r hg.1 X hX hg.2.1, ?_, by omega⟩
    intro i hi hiY
    rcases mem_sb k r i X hi with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hXY i h1 hiY
    · exact hg.2.2 i h1 hiY
  · right
    by_cases h1 : (lv r).Nodup
    · by_cases h2 : ∀ i ∈ lv r, i ∈ lv X → i = k
      · obtain ⟨i, hi, hiY⟩ : ∃ i ∈ lv r, i ∈ lv Y := by
          by_contra hc
          exact hg ⟨h1, h2, fun i hi hiY => hc ⟨i, hi, hiY⟩⟩
        have hin : i ∈ (lv (sb k r X)).toFinset ∩ (lv Y).toFinset :=
          Finset.mem_inter.2 ⟨List.mem_toFinset.2 (mem_sb_r k r i hi X hk),
            List.mem_toFinset.2 hiY⟩
        have := Finset.card_pos.2 ⟨i, hin⟩
        omega
      · obtain ⟨i, hi, hiX, hik⟩ : ∃ i ∈ lv r, i ∈ lv X ∧ i ≠ k := by
          by_contra hc
          exact h2 (fun i hi hiX => by
            by_contra hik
            exact hc ⟨i, hi, hiX, hik⟩)
        have hin : i ∈ ((lv X).toFinset.erase k ∩ (lv r).toFinset) :=
          Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hik, List.mem_toFinset.2 hiX⟩,
            List.mem_toFinset.2 hi⟩
        have := Finset.card_pos.2 ⟨i, hin⟩
        omega
    · have h4 : (lv r).toFinset.card ≤ 1 := hrs.resolve_left h1
      omega

/-- A shared-subformula form: `fill T Φ0` with `Φ0` and `T` read-once on disjoint leaves. -/
def SF (Ψ : Fm) (c : ℕ) : Prop :=
  ∃ T Φ0, Ψ = fill T Φ0 ∧ hh T = false ∧ (lv Φ0).Nodup ∧ (lv T).Nodup ∧
    (∀ i ∈ lv T, i ∉ lv Φ0) ∧ (lv Φ0).toFinset.card + (lv T).toFinset.card ≤ c

/-- The first sharing: a read-once formula meets a gate with an old or repeated input. -/
theorem create (k : ℕ) (t : Bool) (a b : ℕ) (Φ : Fm) (hΦ : hh Φ = false) (hnd : (lv Φ).Nodup)
    (hk : k ∈ lv Φ)
    (hbad : ¬ ((lv (Fm.nd t (Fm.lf a) (Fm.lf b))).Nodup ∧
      ∀ i ∈ lv (Fm.nd t (Fm.lf a) (Fm.lf b)), i ∈ lv Φ → i = k)) :
    SF (sb k (Fm.nd t (Fm.lf a) (Fm.lf b)) Φ) (lv Φ).toFinset.card ∨
    (lv (sb k (Fm.nd t (Fm.lf a) (Fm.lf b)) Φ)).toFinset.card + 1 ≤ (lv Φ).toFinset.card := by
  have hc3 := Finset.card_erase_of_mem (List.mem_toFinset.2 hk)
  have hc4 : 0 < (lv Φ).toFinset.card := Finset.card_pos.2 ⟨k, List.mem_toFinset.2 hk⟩
  have hsub := sub_sb k (Fm.nd t (Fm.lf a) (Fm.lf b)) Φ
  simp only [lv, List.singleton_append] at hbad hsub
  by_cases hab : a = b
  · subst hab
    by_cases hFa : a ∈ lv Φ ∧ a ≠ k
    · right
      have : (lv (sb k (Fm.nd t (Fm.lf a) (Fm.lf a)) Φ)).toFinset ⊆ (lv Φ).toFinset.erase k := by
        intro i hi
        rcases Finset.mem_union.1 (hsub hi) with h | h
        · exact h
        · rw [List.mem_toFinset] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
          subst h
          exact Finset.mem_erase.2 ⟨hFa.2, List.mem_toFinset.2 hFa.1⟩
      have := Finset.card_le_card this
      omega
    · left
      refine ⟨Fm.lf a, sb k (Fm.nd t Fm.hole Fm.hole) Φ, ?_, rfl,
        nodup_sb k _ (by simp [lv]) Φ hnd (by simp [lv]), by simp [lv], ?_, ?_⟩
      · rw [fill_sbh k _ _ Φ hΦ]; rfl
      · intro i hi hi0
        simp only [lv, List.mem_singleton] at hi
        subst hi
        rcases mem_sb k _ i Φ hi0 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact hFa ⟨h1, h2⟩
        · simp [lv] at h1
      · have : (lv (sb k (Fm.nd t Fm.hole Fm.hole) Φ)).toFinset ⊆ (lv Φ).toFinset.erase k := by
          intro i hi
          rw [List.mem_toFinset] at hi
          rcases mem_sb k _ i Φ hi with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Finset.mem_erase.2 ⟨h2, List.mem_toFinset.2 h1⟩
          · simp [lv] at h1
        have := Finset.card_le_card this
        rw [show (lv (Fm.lf a)).toFinset.card = 1 by simp [lv]]
        omega
  · by_cases hFa : a ∈ lv Φ ∧ a ≠ k
    · by_cases hFb : b ∈ lv Φ ∧ b ≠ k
      · right
        have : (lv (sb k (Fm.nd t (Fm.lf a) (Fm.lf b)) Φ)).toFinset ⊆
            (lv Φ).toFinset.erase k := by
          intro i hi
          rcases Finset.mem_union.1 (hsub hi) with h | h
          · exact h
          · rw [List.mem_toFinset] at h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact Finset.mem_erase.2 ⟨hFa.2, List.mem_toFinset.2 hFa.1⟩
            · exact Finset.mem_erase.2 ⟨hFb.2, List.mem_toFinset.2 hFb.1⟩
        have := Finset.card_le_card this
        omega
      · left
        have hka : k ∉ lv (Fm.lf a) := by simp only [lv, List.mem_singleton]; exact fun h => hFa.2 h.symm
        have hnd1 : (lv (sb a Fm.hole Φ)).Nodup := nodup_sb a _ (by simp [lv]) Φ hnd (by simp [lv])
        refine ⟨Fm.lf a, sb k (Fm.nd t Fm.hole (Fm.lf b)) (sb a Fm.hole Φ), ?_, rfl, ?_,
          by simp [lv], ?_, ?_⟩
        · rw [fill_sbx k _ _ hka, fill_pk a Φ hΦ]; rfl
        · refine nodup_sb k _ (by simp [lv]) _ hnd1 ?_
          intro i hi hi1
          simp only [lv, List.nil_append, List.mem_singleton] at hi
          subst hi
          rcases mem_sb a _ i Φ hi1 with ⟨h1, _⟩ | ⟨h1, _⟩
          · by_contra hik; exact hFb ⟨h1, hik⟩
          · simp [lv] at h1
        · intro i hi hi0
          simp only [lv, List.mem_singleton] at hi
          subst hi
          rcases mem_sb k _ i _ hi0 with ⟨h1, _⟩ | ⟨h1, _⟩
          · rcases mem_sb i _ i Φ h1 with ⟨_, h3⟩ | ⟨h3, _⟩
            · exact h3 rfl
            · simp [lv] at h3
          · simp only [lv, List.nil_append, List.mem_singleton] at h1
            exact hab h1
        · have : (lv (sb k (Fm.nd t Fm.hole (Fm.lf b)) (sb a Fm.hole Φ))).toFinset ⊆
              ((lv Φ).toFinset.erase k).erase a ∪ {b} := by
            intro i hi
            rw [List.mem_toFinset] at hi
            rcases mem_sb k _ i _ hi with ⟨h1, h2⟩ | ⟨h1, _⟩
            · rcases mem_sb a _ i Φ h1 with ⟨h3, h4⟩ | ⟨h3, _⟩
              · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h4,
                  Finset.mem_erase.2 ⟨h2, List.mem_toFinset.2 h3⟩⟩)
              · simp [lv] at h3
            · simp only [lv, List.nil_append, List.mem_singleton] at h1
              exact Finset.mem_union_right _ (Finset.mem_singleton.2 h1)
          have h5 := Finset.card_le_card this
          have h6 := Finset.card_union_le (((lv Φ).toFinset.erase k).erase a) {b}
          have h7 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hFa.2,
            List.mem_toFinset.2 hFa.1⟩ : a ∈ (lv Φ).toFinset.erase k)
          have h8 : 0 < ((lv Φ).toFinset.erase k).card := Finset.card_pos.2 ⟨a,
            Finset.mem_erase.2 ⟨hFa.2, List.mem_toFinset.2 hFa.1⟩⟩
          simp only [Finset.card_singleton] at h6
          rw [show ∀ z : ℕ, (lv (Fm.lf z)).toFinset.card = 1 from fun z => by simp [lv]]
          omega
    · by_cases hFb : b ∈ lv Φ ∧ b ≠ k
      · left
        have hkb : k ∉ lv (Fm.lf b) := by simp only [lv, List.mem_singleton]; exact fun h => hFb.2 h.symm
        have hnd1 : (lv (sb b Fm.hole Φ)).Nodup := nodup_sb b _ (by simp [lv]) Φ hnd (by simp [lv])
        refine ⟨Fm.lf b, sb k (Fm.nd t (Fm.lf a) Fm.hole) (sb b Fm.hole Φ), ?_, rfl, ?_,
          by simp [lv], ?_, ?_⟩
        · rw [fill_sbx k _ _ hkb, fill_pk b Φ hΦ]; rfl
        · refine nodup_sb k _ (by simp [lv]) _ hnd1 ?_
          intro i hi hi1
          simp only [lv, List.append_nil, List.mem_singleton] at hi
          subst hi
          rcases mem_sb b _ i Φ hi1 with ⟨h1, _⟩ | ⟨h1, _⟩
          · by_contra hik; exact hFa ⟨h1, hik⟩
          · simp [lv] at h1
        · intro i hi hi0
          simp only [lv, List.mem_singleton] at hi
          subst hi
          rcases mem_sb k _ i _ hi0 with ⟨h1, _⟩ | ⟨h1, _⟩
          · rcases mem_sb i _ i Φ h1 with ⟨_, h3⟩ | ⟨h3, _⟩
            · exact h3 rfl
            · simp [lv] at h3
          · simp only [lv, List.append_nil, List.mem_singleton] at h1
            exact hab h1.symm
        · have : (lv (sb k (Fm.nd t (Fm.lf a) Fm.hole) (sb b Fm.hole Φ))).toFinset ⊆
              ((lv Φ).toFinset.erase k).erase b ∪ {a} := by
            intro i hi
            rw [List.mem_toFinset] at hi
            rcases mem_sb k _ i _ hi with ⟨h1, h2⟩ | ⟨h1, _⟩
            · rcases mem_sb b _ i Φ h1 with ⟨h3, h4⟩ | ⟨h3, _⟩
              · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h4,
                  Finset.mem_erase.2 ⟨h2, List.mem_toFinset.2 h3⟩⟩)
              · simp [lv] at h3
            · simp only [lv, List.append_nil, List.mem_singleton] at h1
              exact Finset.mem_union_right _ (Finset.mem_singleton.2 h1)
          have h5 := Finset.card_le_card this
          have h6 := Finset.card_union_le (((lv Φ).toFinset.erase k).erase b) {a}
          have h7 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hFb.2,
            List.mem_toFinset.2 hFb.1⟩ : b ∈ (lv Φ).toFinset.erase k)
          have h8 : 0 < ((lv Φ).toFinset.erase k).card := Finset.card_pos.2 ⟨b,
            Finset.mem_erase.2 ⟨hFb.2, List.mem_toFinset.2 hFb.1⟩⟩
          simp only [Finset.card_singleton] at h6
          rw [show ∀ z : ℕ, (lv (Fm.lf z)).toFinset.card = 1 from fun z => by simp [lv]]
          omega
      · exfalso
        apply hbad
        refine ⟨by simp [hab], ?_⟩
        intro i hi hiΦ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · by_contra hik; exact hFa ⟨hiΦ, hik⟩
        · by_contra hik; exact hFb ⟨hiΦ, hik⟩

/-- The walk invariant with budget `b`: read-once, or one shared subformula, or two leaves lost. -/
def Inv (b : ℕ) (Φ : Fm) : Prop :=
  hh Φ = false ∧ (((lv Φ).Nodup ∧ (lv Φ).toFinset.card ≤ b) ∨ SF Φ (b - 1) ∧ 1 ≤ b ∨
    (lv Φ).toFinset.card + 2 ≤ b)

theorem step (k : ℕ) (g : Gate) (hl : g.inputs.length ≤ 2) (b : ℕ) (Φ : Fm) (h : Inv b Φ) :
    Inv (b + 1) (sb k (gf g) Φ) := by
  obtain ⟨hΦ, hA | ⟨hB, hb1⟩ | hC⟩ := h
  · refine ⟨by rw [hh_sb k _ (hh_gf g)]; exact hΦ, ?_⟩
    by_cases hk : k ∈ lv Φ
    · rcases gf_shape g with ⟨c, hc⟩ | ⟨t, a, b', hc⟩
      · rw [hc]
        left
        refine ⟨nodup_sb k _ (by simp [lv]) Φ hA.1 (by simp [lv]), ?_⟩
        have := card_sb_le k (Fm.cst c) Φ (by simp [lv])
        omega
      · rw [hc]
        by_cases hgood : (lv (Fm.nd t (Fm.lf a) (Fm.lf b'))).Nodup ∧
            ∀ i ∈ lv (Fm.nd t (Fm.lf a) (Fm.lf b')), i ∈ lv Φ → i = k
        · left
          refine ⟨nodup_sb k _ hgood.1 Φ hA.1 hgood.2, ?_⟩
          have := card_sb_le k (Fm.nd t (Fm.lf a) (Fm.lf b')) Φ
            (le_trans (List.toFinset_card_le _) (by simp [lv]))
          omega
        · rcases create k t a b' Φ hΦ hA.1 hk hgood with ⟨T, Φ0, e, h1, h2, h3, h4, h5⟩ | h
          · right; left
            exact ⟨⟨T, Φ0, e, h1, h2, h3, h4, by omega⟩, by omega⟩
          · right; right; omega
    · rw [sb_id k _ Φ hk]; left; exact ⟨hA.1, by omega⟩
  · obtain ⟨T, Φ0, rfl, hT, h0, hTn, hd, hc⟩ := hB
    refine ⟨by rw [hh_sb k _ (hh_gf g)]; exact hΦ, ?_⟩
    have hr2 := (gf_lv g hl).1
    have hrs := (gf_lv g hl).2
    rw [sb_fill k _ T (hh_gf g) Φ0]
    by_cases hkT : k ∈ lv T
    · rw [sb_id k _ Φ0 (hd k hkT)]
      rcases stepX k (gf g) T Φ0 hr2 hrs hTn hd hkT with ⟨g1, g2, g3⟩ | hbad
      · right; left
        exact ⟨⟨sb k (gf g) T, Φ0, rfl, by rw [hh_sb k _ (hh_gf g)]; exact hT, h0, g1, g2,
          by omega⟩, by omega⟩
      · right; right
        have := card_fill_le (sb k (gf g) T) Φ0
        omega
    · rw [sb_id k _ T hkT]
      by_cases hk0 : k ∈ lv Φ0
      · rcases stepX k (gf g) Φ0 T hr2 hrs h0 (fun i hi hiT => hd i hiT hi) hk0 with
          ⟨g1, g2, g3⟩ | hbad
        · right; left
          exact ⟨⟨T, sb k (gf g) Φ0, rfl, hT, g1, hTn, fun i hiT hi => g2 i hi hiT,
            by omega⟩, by omega⟩
        · right; right
          have := card_fill_le T (sb k (gf g) Φ0)
          rw [Finset.union_comm] at this
          omega
      · rw [sb_id k _ Φ0 hk0]
        right; left
        exact ⟨⟨T, Φ0, rfl, hT, h0, hTn, hd, by omega⟩, by omega⟩
  · refine ⟨by rw [hh_sb k _ (hh_gf g)]; exact hΦ, ?_⟩
    right; right
    have := card_sb_le k (gf g) Φ (gf_lv g hl).1
    omega

theorem walk2 (N : ℕ) (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ b : ℕ, ∀ Φ : Fm, Inv b Φ → ∃ Ψ : Fm,
      (∀ x : List Bool, x.length = N → ev Ψ x = ev Φ (wiresFrom gs x)) ∧
      Inv (b + gs.length) Ψ := by
  induction gs using List.reverseRecOn with
  | nil => intro b Φ h; exact ⟨Φ, fun x _ => by simp [wiresFrom], by simpa using h⟩
  | append_singleton gs g ih =>
    intro b Φ h
    have hgs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
      fun g' h => hg g' (List.mem_append_left _ h)
    have hg1 := hg g (by simp)
    obtain ⟨Ψ, h1, h2⟩ := ih hgs (b + 1) _ (step (N + gs.length) g hg1.2 b Φ h)
    refine ⟨Ψ, fun x hx => ?_, ?_⟩
    · rw [h1 x hx, wiresFrom_snoc, ← gf_eval g hg1.1 hg1.2, ev_sb, length_wiresFrom, hx]
    · have e : b + 1 + gs.length = b + (gs ++ [g]).length := by simp; omega
      rw [← e]; exact h2

/-- **The walk.** A circuit of at most `r` gates that represents `A`, `r` the number of forced
vertices, computes on every input a formula `fill T Φ0`: `Φ0` read-once with holes, `T`
read-once, on disjoint leaves. -/
theorem shared_form {n m s : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (hC : Monotone2 C)
    (hs : C.size ≤ s) (hR : Represents A C)
    (hr : s ≤ (forcedL A).card + (forcedR A).card) :
    ∃ T Φ0 : Fm, hh T = false ∧ (lv Φ0).Nodup ∧ (lv T).Nodup ∧ (∀ i ∈ lv T, i ∉ lv Φ0) ∧
      ∀ x : List Bool, x.length = n + m → ev (fill T Φ0) x = C.eval x := by
  have hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
    fun g hg => ⟨by simpa using (hC g hg).1, (hC g hg).2⟩
  have h0 : Inv 1 (Fm.lf C.output) := ⟨rfl, Or.inl ⟨by simp [lv], by simp [lv]⟩⟩
  obtain ⟨Ψ, h1, hΨh, h2⟩ := walk2 (n + m) C.gates hg 1 _ h0
  have hΨ : ∀ x : List Bool, x.length = n + m → ev Ψ x = C.eval x := fun x hx => h1 x hx
  have h3 := forced_sub A C hC hR Ψ hΨ
  have h5 : C.gates.length ≤ s := hs
  rcases h2 with ⟨hnd, _⟩ | ⟨⟨T, Φ0, e, hT, h0', hTn, hd, _⟩, _⟩ | hc
  · refine ⟨Fm.cst false, Ψ, rfl, hnd, by simp [lv], by simp [lv], fun x hx => ?_⟩
    rw [fill_hf _ Ψ hΨh]; exact hΨ x hx
  · subst e
    exact ⟨T, Φ0, hT, h0', hTn, hd, hΨ⟩
  · omega

/-! ## Two rows and two columns of a shared-subformula formula -/

/-- The pattern of a formula with holes, a hole having pattern `th`. -/
def prH (q : ℕ → ℕ) (th : ℕ) : Fm → ℕ
  | Fm.lf i => q i
  | Fm.cst b => if b then 511 else 0
  | Fm.hole => th
  | Fm.nd t a b => if t then prH q th a &&& prH q th b else prH q th a ||| prH q th b

theorem pr_fill (q : ℕ → ℕ) (T : Fm) : ∀ Φ0 : Fm, pr q (fill T Φ0) = prH q (pr q T) Φ0 := by
  intro Φ0
  induction Φ0 with
  | lf i => rfl
  | cst b => rfl
  | hole => rfl
  | nd t a b iha ihb => simp only [fill, pr, prH, iha, ihb]

/-- The pattern depends on row `0`, row `1`, column `0`, column `1` (`j = 0, 1, 2, 3`). -/
def depb (j p : ℕ) : Bool :=
  if j = 0 then dR 0 p else if j = 1 then dR 1 p else if j = 2 then dC 0 p else dC 1 p

/-- The wire of block line `j`. -/
def wj (r0 r1 c0 c1 j : ℕ) : ℕ := if j = 0 then r0 else if j = 1 then r1 else if j = 2 then c0 else c1

/-- A pattern with a hole flag, as one number. -/
def key (p : ℕ) (h : Bool) : ℕ := 2 * p + if h then 1 else 0

/-- The combination rule: no line both depend on, unless both have the hole and the line is a
leaf of the shared subformula (`s`). -/
def allowed (s e1 e2 : ℕ) : Bool :=
  (List.range 4).all fun j => !(depb j (e1 / 2) && depb j (e2 / 2)) ||
    (e1 % 2 == 1 && e2 % 2 == 1 && s.testBit j)

def comb (t : Bool) (e1 e2 : ℕ) : ℕ :=
  2 * (if t then e1 / 2 &&& e2 / 2 else e1 / 2 ||| e2 / 2) +
    if e1 % 2 == 1 || e2 % 2 == 1 then 1 else 0

def lpat (j : ℕ) : ℕ := [7, 56, 73, 146].getD j 0

/-- A closed set of patterns for hole pattern `t` and shared lines `s`, without the path. -/
def GrpOK (t s : ℕ) (L : List ℕ) : Prop :=
  0 ∈ L ∧ 2 * 511 ∈ L ∧ 2 * t + 1 ∈ L ∧ (∀ j < 4, s.testBit j = false → 2 * lpat j ∈ L) ∧
    (∀ e1 ∈ L, ∀ e2 ∈ L, allowed s e1 e2 = true → comb true e1 e2 ∈ L ∧ comb false e1 e2 ∈ L) ∧
    ∀ e ∈ L, isPath (e / 2) = false

def CLS : List (ℕ × ℕ × List ℕ) := [
  (0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 30, 31, 32, 33, 34, 35, 36, 37,
    46, 47, 48, 49, 54, 55, 62, 63, 112, 113, 114, 115, 116, 117, 118, 119, 126, 127, 146, 147,
    150, 151, 158, 159, 178, 179, 182, 183, 190, 191, 242, 243, 246, 247, 254, 255, 292, 293,
    294, 295, 302, 303, 308, 309, 310, 311, 318, 319, 372, 373, 374, 375, 382, 383, 438, 439,
    446, 447, 502, 503, 510, 511, 1022, 1023]),
  (0, 2, [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 146, 147, 150, 151, 158, 159, 292, 293, 294, 295, 302,
    303, 438, 439, 446, 447, 1022, 1023]),
  (0, 3, [0, 1, 146, 147, 292, 293, 438, 439, 1022, 1023]),
  (0, 5, [0, 1, 32, 33, 112, 113, 292, 293, 372, 373, 1022, 1023]),
  (0, 6, [0, 1, 4, 5, 14, 15, 292, 293, 302, 303, 1022, 1023]),
  (0, 7, [0, 1, 292, 293, 1022, 1023]),
  (0, 8, [0, 1, 2, 3, 14, 15, 16, 17, 18, 19, 30, 31, 112, 113, 114, 115, 126, 127, 146, 147,
    158, 159, 242, 243, 254, 255, 1022, 1023]),
  (0, 9, [0, 1, 16, 17, 112, 113, 146, 147, 242, 243, 1022, 1023]),
  (0, 10, [0, 1, 2, 3, 14, 15, 146, 147, 158, 159, 1022, 1023]),
  (0, 11, [0, 1, 146, 147, 1022, 1023]),
  (0, 12, [0, 1, 14, 15, 112, 113, 126, 127, 1022, 1023]),
  (0, 13, [0, 1, 112, 113, 1022, 1023]),
  (0, 14, [0, 1, 14, 15, 1022, 1023]),
  (0, 15, [0, 1, 1022, 1023]),
  (1, 5, [0, 1, 3, 32, 33, 35, 112, 113, 115, 292, 293, 295, 372, 373, 375, 1022, 1023]),
  (1, 7, [0, 1, 3, 292, 293, 295, 1022, 1023]),
  (1, 13, [0, 1, 3, 112, 113, 115, 1022, 1023]),
  (1, 15, [0, 1, 3, 1022, 1023]),
  (2, 9, [0, 1, 5, 16, 17, 21, 112, 113, 117, 146, 147, 151, 242, 243, 247, 1022, 1023]),
  (2, 11, [0, 1, 5, 146, 147, 151, 1022, 1023]),
  (2, 13, [0, 1, 5, 112, 113, 117, 1022, 1023]),
  (2, 15, [0, 1, 5, 1022, 1023]),
  (3, 13, [0, 1, 7, 112, 113, 119, 1022, 1023]),
  (3, 15, [0, 1, 7, 1022, 1023]),
  (7, 3, [0, 1, 3, 5, 7, 15, 146, 147, 151, 159, 292, 293, 295, 303, 438, 439, 447, 1022, 1023]),
  (7, 5, [0, 1, 5, 15, 32, 33, 37, 47, 112, 113, 117, 127, 292, 293, 303, 372, 373, 383, 1022,
    1023]),
  (7, 7, [0, 1, 5, 15, 292, 293, 303, 1022, 1023]),
  (7, 9, [0, 1, 3, 15, 16, 17, 19, 31, 112, 113, 115, 127, 146, 147, 159, 242, 243, 255, 1022,
    1023]),
  (7, 11, [0, 1, 3, 15, 146, 147, 159, 1022, 1023]),
  (7, 13, [0, 1, 15, 112, 113, 127, 1022, 1023]),
  (7, 15, [0, 1, 15, 1022, 1023]),
  (8, 6, [0, 1, 4, 5, 14, 15, 17, 21, 31, 292, 293, 302, 303, 309, 319, 1022, 1023]),
  (8, 7, [0, 1, 17, 292, 293, 309, 1022, 1023]),
  (8, 14, [0, 1, 14, 15, 17, 31, 1022, 1023]),
  (8, 15, [0, 1, 17, 1022, 1023]),
  (9, 7, [0, 1, 19, 292, 293, 311, 1022, 1023]),
  (9, 15, [0, 1, 19, 1022, 1023]),
  (10, 15, [0, 1, 21, 1022, 1023]),
  (15, 7, [0, 1, 5, 31, 292, 293, 319, 1022, 1023]),
  (15, 15, [0, 1, 31, 1022, 1023]),
  (16, 10, [0, 1, 2, 3, 14, 15, 33, 35, 47, 146, 147, 158, 159, 179, 191, 1022, 1023]),
  (16, 11, [0, 1, 33, 146, 147, 179, 1022, 1023]),
  (16, 14, [0, 1, 14, 15, 33, 47, 1022, 1023]),
  (16, 15, [0, 1, 33, 1022, 1023]),
  (17, 15, [0, 1, 35, 1022, 1023]),
  (18, 11, [0, 1, 37, 146, 147, 183, 1022, 1023]),
  (18, 15, [0, 1, 37, 1022, 1023]),
  (23, 11, [0, 1, 3, 47, 146, 147, 191, 1022, 1023]),
  (23, 15, [0, 1, 47, 1022, 1023]),
  (24, 14, [0, 1, 14, 15, 49, 63, 1022, 1023]),
  (24, 15, [0, 1, 49, 1022, 1023]),
  (27, 15, [0, 1, 55, 1022, 1023]),
  (31, 15, [0, 1, 63, 1022, 1023]),
  (56, 2, [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 17, 19, 21, 31, 33, 35, 37, 47, 49, 51, 53, 55, 63,
    113, 115, 117, 119, 127, 146, 147, 150, 151, 158, 159, 179, 183, 191, 243, 247, 255, 292,
    293, 294, 295, 302, 303, 309, 311, 319, 373, 375, 383, 438, 439, 446, 447, 503, 511, 1022,
    1023]),
  (56, 3, [0, 1, 17, 33, 49, 113, 146, 147, 179, 243, 292, 293, 309, 373, 438, 439, 503, 1022,
    1023]),
  (56, 6, [0, 1, 4, 5, 14, 15, 33, 37, 47, 113, 117, 127, 292, 293, 302, 303, 373, 383, 1022,
    1023]),
  (56, 7, [0, 1, 33, 113, 292, 293, 373, 1022, 1023]),
  (56, 10, [0, 1, 2, 3, 14, 15, 17, 19, 31, 113, 115, 127, 146, 147, 158, 159, 243, 255, 1022,
    1023]),
  (56, 11, [0, 1, 17, 113, 146, 147, 243, 1022, 1023]),
  (56, 14, [0, 1, 14, 15, 113, 127, 1022, 1023]),
  (56, 15, [0, 1, 113, 1022, 1023]),
  (57, 7, [0, 1, 33, 115, 292, 293, 375, 1022, 1023]),
  (57, 15, [0, 1, 115, 1022, 1023]),
  (58, 11, [0, 1, 17, 117, 146, 147, 247, 1022, 1023]),
  (58, 15, [0, 1, 117, 1022, 1023]),
  (59, 15, [0, 1, 119, 1022, 1023]),
  (63, 3, [0, 1, 19, 37, 55, 127, 146, 147, 183, 255, 292, 293, 311, 383, 438, 439, 511, 1022,
    1023]),
  (63, 7, [0, 1, 37, 127, 292, 293, 383, 1022, 1023]),
  (63, 11, [0, 1, 19, 127, 146, 147, 255, 1022, 1023]),
  (63, 15, [0, 1, 127, 1022, 1023]),
  (73, 5, [0, 1, 17, 32, 33, 49, 112, 113, 147, 179, 243, 292, 293, 309, 372, 373, 439, 503,
    1022, 1023]),
  (73, 6, [0, 1, 3, 4, 5, 7, 14, 15, 147, 151, 159, 292, 293, 295, 302, 303, 439, 447, 1022,
    1023]),
  (73, 7, [0, 1, 147, 292, 293, 439, 1022, 1023]),
  (73, 12, [0, 1, 3, 14, 15, 17, 19, 31, 112, 113, 115, 126, 127, 147, 159, 243, 255, 1022,
    1023]),
  (73, 13, [0, 1, 17, 112, 113, 147, 243, 1022, 1023]),
  (73, 14, [0, 1, 3, 14, 15, 147, 159, 1022, 1023]),
  (73, 15, [0, 1, 147, 1022, 1023]),
  (75, 13, [0, 1, 17, 112, 113, 151, 247, 1022, 1023]),
  (75, 15, [0, 1, 151, 1022, 1023]),
  (79, 5, [0, 1, 5, 17, 21, 32, 33, 37, 49, 112, 113, 117, 159, 191, 255, 292, 293, 309, 372,
    373, 447, 511, 1022, 1023]),
  (79, 7, [0, 1, 5, 159, 292, 293, 447, 1022, 1023]),
  (79, 13, [0, 1, 17, 112, 113, 159, 255, 1022, 1023]),
  (79, 15, [0, 1, 159, 1022, 1023]),
  (89, 14, [0, 1, 3, 14, 15, 179, 191, 1022, 1023]),
  (89, 15, [0, 1, 179, 1022, 1023]),
  (91, 15, [0, 1, 183, 1022, 1023]),
  (95, 15, [0, 1, 191, 1022, 1023]),
  (121, 6, [0, 1, 3, 4, 5, 7, 14, 15, 33, 35, 37, 47, 243, 247, 255, 292, 293, 295, 302, 303,
    503, 511, 1022, 1023]),
  (121, 7, [0, 1, 33, 243, 292, 293, 503, 1022, 1023]),
  (121, 14, [0, 1, 3, 14, 15, 243, 255, 1022, 1023]),
  (121, 15, [0, 1, 243, 1022, 1023]),
  (123, 15, [0, 1, 247, 1022, 1023]),
  (127, 7, [0, 1, 37, 255, 292, 293, 511, 1022, 1023]),
  (127, 15, [0, 1, 255, 1022, 1023]),
  (146, 8, [0, 1, 2, 3, 5, 7, 14, 15, 16, 17, 18, 19, 21, 30, 31, 33, 35, 37, 39, 47, 49, 53, 55,
    63, 112, 113, 114, 115, 117, 119, 126, 127, 146, 147, 151, 158, 159, 179, 183, 191, 242, 243,
    247, 254, 255, 293, 295, 303, 309, 311, 319, 373, 375, 383, 439, 447, 503, 511, 1022, 1023]),
  (146, 9, [0, 1, 16, 17, 33, 49, 112, 113, 146, 147, 179, 242, 243, 293, 309, 373, 439, 503,
    1022, 1023]),
  (146, 10, [0, 1, 2, 3, 5, 7, 14, 15, 146, 147, 151, 158, 159, 293, 295, 303, 439, 447, 1022,
    1023]),
  (146, 11, [0, 1, 146, 147, 293, 439, 1022, 1023]),
  (146, 12, [0, 1, 5, 14, 15, 33, 37, 47, 112, 113, 117, 126, 127, 293, 303, 373, 383, 1022,
    1023]),
  (146, 13, [0, 1, 33, 112, 113, 293, 373, 1022, 1023]),
  (146, 14, [0, 1, 5, 14, 15, 293, 303, 1022, 1023]),
  (146, 15, [0, 1, 293, 1022, 1023]),
  (147, 13, [0, 1, 33, 112, 113, 295, 375, 1022, 1023]),
  (147, 15, [0, 1, 295, 1022, 1023]),
  (151, 9, [0, 1, 3, 16, 17, 19, 33, 35, 49, 112, 113, 115, 146, 147, 179, 242, 243, 303, 319,
    383, 447, 511, 1022, 1023]),
  (151, 11, [0, 1, 3, 146, 147, 303, 447, 1022, 1023]),
  (151, 13, [0, 1, 33, 112, 113, 303, 383, 1022, 1023]),
  (151, 15, [0, 1, 303, 1022, 1023]),
  (154, 14, [0, 1, 5, 14, 15, 309, 319, 1022, 1023]),
  (154, 15, [0, 1, 309, 1022, 1023]),
  (155, 15, [0, 1, 311, 1022, 1023]),
  (159, 15, [0, 1, 319, 1022, 1023]),
  (186, 10, [0, 1, 2, 3, 5, 7, 14, 15, 17, 19, 21, 31, 146, 147, 151, 158, 159, 373, 375, 383,
    503, 511, 1022, 1023]),
  (186, 11, [0, 1, 17, 146, 147, 373, 503, 1022, 1023]),
  (186, 14, [0, 1, 5, 14, 15, 373, 383, 1022, 1023]),
  (186, 15, [0, 1, 373, 1022, 1023]),
  (187, 15, [0, 1, 375, 1022, 1023]),
  (191, 11, [0, 1, 19, 146, 147, 383, 511, 1022, 1023]),
  (191, 15, [0, 1, 383, 1022, 1023]),
  (219, 12, [0, 1, 7, 14, 15, 49, 55, 63, 112, 113, 119, 126, 127, 439, 447, 503, 511, 1022,
    1023]),
  (219, 13, [0, 1, 49, 112, 113, 439, 503, 1022, 1023]),
  (219, 14, [0, 1, 7, 14, 15, 439, 447, 1022, 1023]),
  (219, 15, [0, 1, 439, 1022, 1023]),
  (223, 13, [0, 1, 49, 112, 113, 447, 511, 1022, 1023]),
  (223, 15, [0, 1, 447, 1022, 1023]),
  (251, 14, [0, 1, 7, 14, 15, 503, 511, 1022, 1023]),
  (251, 15, [0, 1, 503, 1022, 1023]),
  (255, 15, [0, 1, 511, 1022, 1023]),
  (511, 0, [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 30, 31, 32, 33, 34, 35, 36,
    37, 46, 47, 48, 49, 54, 55, 62, 63, 112, 113, 114, 115, 116, 117, 118, 119, 126, 127, 146,
    147, 150, 151, 158, 159, 178, 179, 182, 183, 190, 191, 242, 243, 246, 247, 254, 255, 292,
    293, 294, 295, 302, 303, 308, 309, 310, 311, 318, 319, 372, 373, 374, 375, 382, 383, 438,
    439, 446, 447, 502, 503, 510, 511, 1022, 1023]),
  (511, 2, [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 146, 147, 150, 151, 158, 159, 292, 293, 294, 295,
    302, 303, 438, 439, 446, 447, 1022, 1023]),
  (511, 3, [0, 1, 146, 147, 292, 293, 438, 439, 1022, 1023]),
  (511, 5, [0, 1, 32, 33, 112, 113, 292, 293, 372, 373, 1022, 1023]),
  (511, 6, [0, 1, 4, 5, 14, 15, 292, 293, 302, 303, 1022, 1023]),
  (511, 7, [0, 1, 292, 293, 1022, 1023]),
  (511, 8, [0, 1, 2, 3, 14, 15, 16, 17, 18, 19, 30, 31, 112, 113, 114, 115, 126, 127, 146, 147,
    158, 159, 242, 243, 254, 255, 1022, 1023]),
  (511, 9, [0, 1, 16, 17, 112, 113, 146, 147, 242, 243, 1022, 1023]),
  (511, 10, [0, 1, 2, 3, 14, 15, 146, 147, 158, 159, 1022, 1023]),
  (511, 11, [0, 1, 146, 147, 1022, 1023]),
  (511, 12, [0, 1, 14, 15, 112, 113, 126, 127, 1022, 1023]),
  (511, 13, [0, 1, 112, 113, 1022, 1023]),
  (511, 14, [0, 1, 14, 15, 1022, 1023]),
  (511, 15, [0, 1, 1022, 1023])]


local instance (t s : ℕ) (L : List ℕ) : Decidable (GrpOK t s L) := by
  unfold GrpOK; infer_instance

def look (t s : ℕ) : List ℕ :=
  ((CLS.find? fun g => g.1 == t && g.2.1 == s).map fun g => g.2.2).getD []

/-- Unless the shared lines are exactly row `0` or exactly column `0`, the closed set of patterns
for every read-once hole pattern misses the path. -/
theorem cover : ∀ t ∈ roPat, ∀ s < 16, (∀ j < 4, depb j t = true → s.testBit j = true) →
    s ≠ 1 → s ≠ 4 → GrpOK t s (look t s) := by decide +kernel

theorem key_div (p : ℕ) (h : Bool) : key p h / 2 = p := by cases h <;> simp [key]; omega

theorem key_mod (p : ℕ) (h : Bool) : (key p h % 2 == 1) = h := by
  cases h <;> simp [key]

theorem depb_mem (P : ℕ → ℕ → List Bool) (q : ℕ → ℕ)
    (hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false)
    (r0 r1 c0 c1 N : ℕ)
    (hXR : ∀ a0 < 2, ∀ c < 3, ∀ i, i ≠ rw3 r0 r1 N a0 →
      (P a0 c).getD i false = (P 2 c).getD i false)
    (hXC : ∀ cc < 2, ∀ a < 3, ∀ i, i ≠ rw3 c0 c1 N cc →
      (P a cc).getD i false = (P a 2).getD i false)
    (j : ℕ) (hj : j < 4) (Φ : Fm) (h : depb j (pr q Φ) = true) : wj r0 r1 c0 c1 j ∈ lv Φ := by
  interval_cases j
  · have := dR_mem P q hq 0 (rw3 r0 r1 N 0) (by omega) (hXR 0 (by omega)) Φ (by simpa [depb] using h)
    simpa [wj, rw3] using this
  · have := dR_mem P q hq 1 (rw3 r0 r1 N 1) (by omega) (hXR 1 (by omega)) Φ (by simpa [depb] using h)
    simpa [wj, rw3] using this
  · have := dC_mem P q hq 0 (rw3 c0 c1 N 0) (by omega) (hXC 0 (by omega)) Φ (by simpa [depb] using h)
    simpa [wj, rw3] using this
  · have := dC_mem P q hq 1 (rw3 c0 c1 N 1) (by omega) (hXC 1 (by omega)) Φ (by simpa [depb] using h)
    simpa [wj, rw3] using this

theorem shared_ind (P : ℕ → ℕ → List Bool) (q : ℕ → ℕ)
    (hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false)
    (r0 r1 c0 c1 N : ℕ)
    (hXR : ∀ a0 < 2, ∀ c < 3, ∀ i, i ≠ rw3 r0 r1 N a0 →
      (P a0 c).getD i false = (P 2 c).getD i false)
    (hXC : ∀ cc < 2, ∀ a < 3, ∀ i, i ≠ rw3 c0 c1 N cc →
      (P a cc).getD i false = (P a 2).getD i false)
    (hqw : ∀ j < 4, q (wj r0 r1 c0 c1 j) = lpat j)
    (hqo : ∀ i, (∀ j < 4, i ≠ wj r0 r1 c0 c1 j) → q i = 0)
    (T : Fm) (s : ℕ) (hs : ∀ j < 4, s.testBit j = decide (wj r0 r1 c0 c1 j ∈ lv T))
    (L : List ℕ) (hL : GrpOK (pr q T) s L) :
    ∀ Φ0 : Fm, (lv Φ0).Nodup → (∀ i ∈ lv T, i ∉ lv Φ0) →
      key (prH q (pr q T) Φ0) (hh Φ0) ∈ L := by
  obtain ⟨g0, g511, gt, gleaf, gcl, _⟩ := hL
  intro Φ0
  induction Φ0 with
  | lf i =>
    intro _ hd
    simp only [prH, hh, key]
    by_cases hi : ∃ j < 4, i = wj r0 r1 c0 c1 j
    · obtain ⟨j, hj, rfl⟩ := hi
      rw [hqw j hj]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      refine gleaf j hj ?_
      rw [hs j hj, decide_eq_false_iff_not]
      exact fun hT => hd _ hT (by simp [lv])
    · rw [hqo i (fun j hj e => hi ⟨j, hj, e⟩)]
      simpa using g0
  | cst b => intro _ _; cases b <;> simpa [prH, hh, key] using (by assumption : _)
  | hole => intro _ _; simpa [prH, hh, key, Nat.mul_comm] using gt
  | nd t x y ihx ihy =>
    intro hnd hd
    simp only [lv] at hnd hd
    rw [List.nodup_append] at hnd
    obtain ⟨hx, hy, hxy⟩ := hnd
    have ex := ihx hx (fun i hi hix => hd i hi (List.mem_append_left _ hix))
    have ey := ihy hy (fun i hi hiy => hd i hi (List.mem_append_right _ hiy))
    have hmem : ∀ (z : Fm), (∀ i ∈ lv T, i ∉ lv z) → ∀ j < 4,
        depb j (prH q (pr q T) z) = true →
        wj r0 r1 c0 c1 j ∈ lv z ∨ (hh z = true ∧ wj r0 r1 c0 c1 j ∈ lv T) := by
      intro z _ j hj h
      rw [← pr_fill] at h
      exact mem_fill T _ z (depb_mem P q hq r0 r1 c0 c1 N hXR hXC j hj _ h)
    have hal : allowed s (key (prH q (pr q T) x) (hh x)) (key (prH q (pr q T) y) (hh y)) = true := by
      unfold allowed
      rw [List.all_eq_true]
      intro j hj
      rw [List.mem_range] at hj
      rw [key_div, key_div, key_mod, key_mod]
      cases h1 : depb j (prH q (pr q T) x) <;> cases h2 : depb j (prH q (pr q T) y) <;>
        simp only [Bool.and_false, Bool.not_false, Bool.true_or, Bool.and_true,
          Bool.not_true, Bool.false_or]
      have m1 := hmem x (fun i hi hix => hd i hi (List.mem_append_left _ hix)) j hj h1
      have m2 := hmem y (fun i hi hiy => hd i hi (List.mem_append_right _ hiy)) j hj h2
      rcases m1 with m1 | ⟨m1, m1'⟩
      · rcases m2 with m2 | ⟨_, m2'⟩
        · exact absurd rfl (hxy _ m1 _ m2)
        · exact absurd (List.mem_append_left _ m1) (hd _ m2')
      · rcases m2 with m2 | ⟨m2, _⟩
        · exact absurd (List.mem_append_right _ m2) (hd _ m1')
        · rw [m1, m2, hs j hj]
          simpa using m1'
    have hc := gcl _ ex _ ey hal
    cases t
    · have e : key (prH q (pr q T) (Fm.nd false x y)) (hh (Fm.nd false x y)) =
          comb false (key (prH q (pr q T) x) (hh x)) (key (prH q (pr q T) y) (hh y)) := by
        simp only [comb, key_div, key_mod]
        simp [prH, hh, key]
      rw [e]; exact hc.2
    · have e : key (prH q (pr q T) (Fm.nd true x y)) (hh (Fm.nd true x y)) =
          comb true (key (prH q (pr q T) x) (hh x)) (key (prH q (pr q T) y) (hh y)) := by
        simp only [comb, key_div, key_mod]
        simp [prH, hh, key]
      rw [e]; exact hc.1

/-- Four bits as a number. -/
def mkS (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + if b3 then 8 else 0

theorem mkS_prop : ∀ b0 b1 b2 b3 : Bool, mkS b0 b1 b2 b3 < 16 ∧
    (mkS b0 b1 b2 b3).testBit 0 = b0 ∧ (mkS b0 b1 b2 b3).testBit 1 = b1 ∧
    (mkS b0 b1 b2 b3).testBit 2 = b2 ∧ (mkS b0 b1 b2 b3).testBit 3 = b3 ∧
    (mkS b0 b1 b2 b3 = 1 ↔ (b0 && !b1 && !b2 && !b3) = true) ∧
    (mkS b0 b1 b2 b3 = 4 ↔ (b2 && !b0 && !b1 && !b3) = true) := by decide

/-- The middle-vertex condition: of the four lines, exactly `a` or exactly `c` is shared. -/
def midOK (f : ℕ → Bool) (a a' c c' : ℕ) : Bool :=
  (f a && !f a' && !f c && !f c') || (f c && !f a && !f a' && !f c')

/-- **Every induced path sees the shared subformula through one middle vertex.** If a circuit
that represents `A` computes `fill T Φ0` (as `shared_form` gives), then for every induced path
`u'`–`v`–`u`–`v'` with a zero in row `u` and in column `v`, the leaves of `T` among the four
lines are exactly `u` or exactly `v`. -/
theorem shared_P4 {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (hC : Monotone2 C)
    (hR : Represents A C) (T Φ0 : Fm) (hTn : (lv T).Nodup) (h0 : (lv Φ0).Nodup)
    (hd : ∀ i ∈ lv T, i ∉ lv Φ0)
    (hΨ : ∀ x : List Bool, x.length = n + m → ev (fill T Φ0) x = C.eval x)
    (u u' w' : Fin n) (v v' w : Fin m)
    (h1 : A u v = true) (h2 : A u v' = true) (h3 : A u' v = true) (h4 : A u' v' = false)
    (h5 : A u w = false) (h6 : A w' v = false) :
    midOK (fun i => decide (i ∈ lv T)) u u' (n + v) (n + v') = true := by
  have hu : (u : ℕ) ≠ u' := fun e => by
    rw [show u = u' from Fin.ext e, h4] at h2; exact Bool.noConfusion h2
  have hv : (v : ℕ) ≠ v' := fun e => by
    rw [show v = v' from Fin.ext e, h4] at h3; exact Bool.noConfusion h3
  have u1 := u.2
  have u2 := u'.2
  have v1 := v.2
  have v2 := v'.2
  let P : ℕ → ℕ → List Bool := fun a c =>
    ptl (n + m) (rw3 u u' (n + m) a) (rw3 (n + v) (n + v') (n + m) c)
  let q : ℕ → ℕ := lp u u' (n + v) (n + v')
  have hq : ∀ i a c, a < 3 → c < 3 → (q i).testBit (3 * a + c) = (P a c).getD i false :=
    fun i a c ha hc => lp_bit (n + m) u u' (n + v) (n + v') (by omega) (by omega) (by omega)
      (by omega) hu (by omega) (by omega) (by omega) (by omega) (by omega) i a c ha hc
  have hXR : ∀ a0 < 2, ∀ c < 3, ∀ i, i ≠ rw3 u u' (n + m) a0 →
      (P a0 c).getD i false = (P 2 c).getD i false := by
    intro a0 _ c _ i hi
    simp only [P, ptl_getD, decide_eq_decide]
    have : rw3 (u : ℕ) u' (n + m) 2 = n + m := rfl
    rw [this]
    omega
  have hXC : ∀ c0 < 2, ∀ a < 3, ∀ i, i ≠ rw3 (n + v) (n + v') (n + m) c0 →
      (P a c0).getD i false = (P a 2).getD i false := by
    intro c0 _ a _ i hi
    simp only [P, ptl_getD, decide_eq_decide]
    have : rw3 (n + (v : ℕ)) (n + v') (n + m) 2 = n + m := rfl
    rw [this]
    omega
  have d1 : (n + v : ℕ) ≠ u := by omega
  have d2 : (n + v : ℕ) ≠ u' := by omega
  have d3 : (n + v' : ℕ) ≠ u := by omega
  have d4 : (n + v' : ℕ) ≠ u' := by omega
  have d5 : (n + v' : ℕ) ≠ n + v := by omega
  have d6 : (u' : ℕ) ≠ u := fun e => hu e.symm
  have d7 : (v' : ℕ) ≠ v := fun e => hv e.symm
  have hqw : ∀ j < 4, q (wj u u' (n + v) (n + v') j) = lpat j := by
    intro j hj
    interval_cases j <;> simp [q, lp, wj, lpat, d1, d2, d3, d4, d6, d7]
  have hqo : ∀ i, (∀ j < 4, i ≠ wj u u' (n + v) (n + v') j) → q i = 0 := by
    intro i hi
    have e0 := hi 0 (by omega)
    have e1 := hi 1 (by omega)
    have e2 := hi 2 (by omega)
    have e3 := hi 3 (by omega)
    simp [wj] at e0 e1 e2 e3
    simp [q, lp, e0, e1, e2, e3]
  obtain ⟨hs16, s0, s1, s2, s3, sOne, sFour⟩ := mkS_prop (decide ((u : ℕ) ∈ lv T))
    (decide ((u' : ℕ) ∈ lv T)) (decide (n + (v : ℕ) ∈ lv T)) (decide (n + (v' : ℕ) ∈ lv T))
  set s := mkS (decide ((u : ℕ) ∈ lv T)) (decide ((u' : ℕ) ∈ lv T))
    (decide (n + (v : ℕ) ∈ lv T)) (decide (n + (v' : ℕ) ∈ lv T)) with hsdef
  have hs : ∀ j < 4, s.testBit j = decide (wj u u' (n + v) (n + v') j ∈ lv T) := by
    intro j hj
    interval_cases j
    · rw [s0]; rfl
    · rw [s1]; rfl
    · rw [s2]; rfl
    · rw [s3]; rfl
  have ht := ro_roPat P q hq (fun i => lp_roPat _ _ _ _ i) _ _ hXR hXC T hTn
  have hdep : ∀ j < 4, depb j (pr q T) = true → s.testBit j = true := by
    intro j hj h
    rw [hs j hj, decide_eq_true_eq]
    exact depb_mem P q hq u u' (n + v) (n + v') (n + m) hXR hXC j hj T h
  by_contra hmid
  have n1 : s ≠ 1 := by
    intro e; apply hmid; have h := sOne.1 e; simp only [midOK, Bool.or_eq_true]; exact Or.inl h
  have n4 : s ≠ 4 := by
    intro e; apply hmid; have h := sFour.1 e; simp only [midOK, Bool.or_eq_true]; exact Or.inr h
  have hL := cover _ ht s hs16 hdep n1 n4
  have hk := shared_ind P q hq u u' (n + v) (n + v') (n + m) hXR hXC hqw hqo T s hs _ hL Φ0 h0 hd
  have hpath := hL.2.2.2.2.2 _ hk
  rw [key_div, ← pr_fill] at hpath
  -- the values of the circuit at the nine inputs
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ x, C.eval x = (wiresFrom C.gates x).getD C.output false := fun x => rfl
  have hv0 : ∀ a c, a < 3 → c < 3 → (pr q (fill T Φ0)).testBit (3 * a + c) = C.eval (P a c) :=
    fun a c ha hc => (pr_bit P q hq _ a c ha hc).trans (hΨ _ (ptl_length _ _ _))
  have hlow : ∀ r c r' c', (∀ i, i < n + m → (i = r ∨ i = c) → (i = r' ∨ i = c')) →
      C.eval (ptl (n + m) r' c') = false → C.eval (ptl (n + m) r c) = false := by
    intro r c r' c' h he
    cases hx : C.eval (ptl (n + m) r c)
    · rfl
    · rw [hev] at hx he
      have := mono C.gates hop (ptl (n + m) r c) (ptl (n + m) r' c') (by simp [ptl_length])
        (fun i => by
        rw [ptl_getD, ptl_getD, decide_eq_true_eq, decide_eq_true_eq]
        exact fun ⟨a, b⟩ => ⟨a, h i a b⟩) C.output hx
      rw [he] at this; exact Bool.noConfusion this
  have e11 : C.eval (ptl (n + m) u' (n + v')) = false := by rw [← oneEach_ptl, hR, h4]
  have b0 : (pr q (fill T Φ0)).testBit 0 = true := (hv0 0 0 (by omega) (by omega)).trans (by
    show C.eval (ptl (n + m) u (n + v)) = true
    rw [← oneEach_ptl, hR, h1])
  have b1 : (pr q (fill T Φ0)).testBit 1 = true := (hv0 0 1 (by omega) (by omega)).trans (by
    show C.eval (ptl (n + m) u (n + v')) = true
    rw [← oneEach_ptl, hR, h2])
  have b3 : (pr q (fill T Φ0)).testBit 3 = true := (hv0 1 0 (by omega) (by omega)).trans (by
    show C.eval (ptl (n + m) u' (n + v)) = true
    rw [← oneEach_ptl, hR, h3])
  have b4 : (pr q (fill T Φ0)).testBit 4 = false := (hv0 1 1 (by omega) (by omega)).trans e11
  have b2 : (pr q (fill T Φ0)).testBit 2 = false := (hv0 0 2 (by omega) (by omega)).trans
    (hlow u (n + m) u (n + w) (fun i _ h => by omega) (by rw [← oneEach_ptl, hR, h5]))
  have b5 : (pr q (fill T Φ0)).testBit 5 = false := (hv0 1 2 (by omega) (by omega)).trans
    (hlow u' (n + m) u' (n + v') (fun i _ h => by omega) e11)
  have b6 : (pr q (fill T Φ0)).testBit 6 = false := (hv0 2 0 (by omega) (by omega)).trans
    (hlow (n + m) (n + v) w' (n + v) (fun i _ h => by omega) (by rw [← oneEach_ptl, hR, h6]))
  have b7 : (pr q (fill T Φ0)).testBit 7 = false := (hv0 2 1 (by omega) (by omega)).trans
    (hlow (n + m) (n + v') u' (n + v') (fun i _ h => by omega) e11)
  have b8 : (pr q (fill T Φ0)).testBit 8 = false := (hv0 2 2 (by omega) (by omega)).trans
    (hlow (n + m) (n + m) u' (n + v') (fun i _ h => by omega) e11)
  simp [isPath, b0, b1, b2, b3, b4, b5, b6, b7, b8] at hpath

/-- An induced path on two rows and two columns, with a zero in row `u` and in column `v`. -/
structure PW (n m : ℕ) where
  u : Fin n
  u' : Fin n
  w' : Fin n
  v : Fin m
  v' : Fin m
  w : Fin m

/-- `x` is such a path in `A`: edges `u v`, `u v'`, `u' v`, the non-edge `u' v'`, and the zeros
`A u w` and `A w' v`. -/
def PW.ok {n m : ℕ} (A : Fin n → Fin m → Bool) (x : PW n m) : Bool :=
  A x.u x.v && A x.u x.v' && A x.u' x.v && !A x.u' x.v' && !A x.u x.w && !A x.w' x.v

/-- **Forced reads plus two.** Give induced paths whose middle-vertex conditions no set of
lines meets all at once. Then no circuit of AND and OR gates of fan-in at most two with at most
as many gates as forced vertices represents `A`. -/
theorem shared_lower {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) (W : List (PW n m))
    (hW : ∀ x ∈ W, x.ok A = true)
    (hcert : ∀ S < 2 ^ (n + m), ¬ ∀ x ∈ W,
      midOK (fun i => S.testBit i) x.u x.u' (n + x.v) (n + x.v') = true)
    (hs : s ≤ (forcedL A).card + (forcedR A).card) : ¬ RepSizeAtMost A s := by
  rintro ⟨C, hC, hsz, hR⟩
  obtain ⟨T, Φ0, _, h0, hTn, hd, hΨ⟩ := shared_form A C hC hsz hR hs
  let S := Nat.ofBits fun i : Fin (n + m) => decide ((i : ℕ) ∈ lv T)
  have hS : ∀ i < n + m, S.testBit i = decide (i ∈ lv T) := by
    intro i hi
    simp only [S]
    rw [Nat.testBit_ofBits_lt _ _ hi]
  have hSlt : S < 2 ^ (n + m) := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    simp only [S]
    rw [Nat.testBit_ofBits_ge _ _ hi]
  apply hcert S hSlt
  intro x hx
  have hok := hW x hx
  simp only [PW.ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hok
  have hm := shared_P4 A C hC hR T Φ0 hTn h0 hd hΨ x.u x.u' x.w' x.v x.v' x.w k1 k2 k3 k4 k5 k6
  have a1 := x.u.2
  have a2 := x.u'.2
  have a3 := x.v.2
  have a4 := x.v'.2
  simp only [midOK] at hm ⊢
  rw [hS _ (by omega), hS _ (by omega), hS _ (by omega), hS _ (by omega)]
  exact hm


/-! ## A local plus-two lemma: an induced path on three rows and three columns -/

/-- **Forced reads plus two, local form.** If rows `a, b, c` and columns `x, y, z` carry the induced
path `c x a y b z` (edges `cx, ax, ay, by, bz`; `cy, az, bx` absent; `cz` may be an edge, so a
6-cycle qualifies too), then no circuit of AND
and OR gates of fan-in at most two with at most as many gates as forced vertices represents `A`.
The three induced paths on two rows and two columns inside it (middle vertices `{a, x}`, `{a, y}`,
`{b, y}`) cannot all see the shared subformula through exactly one middle vertex. -/
theorem p6_lower {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) (a b c : Fin n) (x y z : Fin m)
    (e1 : A c x = true) (e2 : A a x = true) (e3 : A a y = true) (e4 : A b y = true)
    (e5 : A b z = true) (z1 : A c y = false) (z3 : A a z = false) (z4 : A b x = false) (hs : s ≤ (forcedL A).card + (forcedR A).card) :
    ¬ RepSizeAtMost A s := by
  rintro ⟨C, hC, hsz, hR⟩
  obtain ⟨T, Φ0, _, h0, hTn, hd, hΨ⟩ := shared_form A C hC hsz hR hs
  have m1 := shared_P4 A C hC hR T Φ0 hTn h0 hd hΨ a c b x y z e2 e3 e1 z1 z3 z4
  have m2 := shared_P4 A C hC hR T Φ0 hTn h0 hd hΨ a b c y x z e3 e2 e4 z4 z3 z1
  have m3 := shared_P4 A C hC hR T Φ0 hTn h0 hd hΨ b a c y z x e4 e5 e3 z3 z4 z1
  simp only [midOK] at m1 m2 m3
  revert m1 m2 m3
  generalize decide ((a : ℕ) ∈ lv T) = pa
  generalize decide ((b : ℕ) ∈ lv T) = pb
  generalize decide ((c : ℕ) ∈ lv T) = pc
  generalize decide (n + (x : ℕ) ∈ lv T) = px
  generalize decide (n + (y : ℕ) ∈ lv T) = py
  generalize decide (n + (z : ℕ) ∈ lv T) = pz
  revert pa pb pc px py pz
  decide

end PEqualNP.MetaComplexity.SharedLower
