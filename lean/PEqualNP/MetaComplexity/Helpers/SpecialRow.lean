import PEqualNP.MetaComplexity.Helpers.SharedLower
import PEqualNP.Outside.L_meta_19535
import PEqualNP.Outside.L_meta_20577
import PEqualNP.Outside.L_meta_17183

/-!
# Special-row patterns: one gate over L-meta-19534, L-meta-20543 and L-meta-20576; equality

Scratch composition (not a unit). In the three special-row matrices every row and every column is
forced in the sense of `RepReads` (`forcedL`, `forcedR`), so `r = 2 n`, and each contains an
induced path `c x a y b z` on three rows and three columns. `SharedLower.p6_lower` then rules out
every circuit of at most `2 n` gates, so `repSize ≥ 2 n + 1`:

* L-meta-19534 pattern (`n ≥ 3`): rows `a, b, c = 2, 0, 1`, columns `x, y, z = 0, 1, n - 1`.
  With L-meta-19535 (`≤ 2 n + 1`) this is exact.
* L-meta-20543 pattern (`n ≥ 4`): rows `3, 0, 2`, columns `0, 2, 3`. L-meta-20544 gives
  `≤ 2 n + 2`; the circuit `up20543` below has `2 n + 1` gates, so this is exact too.
* L-meta-20576 pattern (`n ≥ 4`): rows `n - 1, 1, 0`, columns `2, 0, 3`. With L-meta-20577
  (`≤ 2 n + 1`) this is exact.

Equality `u = v` on `Fin N`: `Monotone2` circuits are `FanInTwo`, so L-meta-17183 gives
`repSize ≥ 2 N - 1` for `N ≥ 2` (so does `RepReads.reads_le`, with `r = 2 N`), and the OR of the
`N` ANDs `x_i ∧ y_i` has `2 N - 1` gates. So the equality matrix has `repSize = 2 N - 1` exactly.
-/

namespace PEqualNP.SpecialRow

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.RepReads PEqualNP.MetaComplexity.SharedLower

/-! ## Every line forced, plus an induced six-vertex path -/

theorem forcedL_card {n m : ℕ} (A : Fin n → Fin m → Bool)
    (h : ∀ u, ∃ v, A u v = true ∧ ∃ u', A u' v = false) : (forcedL A).card = n := by
  unfold forcedL
  rw [Finset.filter_true_of_mem (fun u _ => h u), Finset.card_univ, Fintype.card_fin]

theorem forcedR_card {n m : ℕ} (A : Fin n → Fin m → Bool)
    (h : ∀ v, ∃ u, A u v = true ∧ ∃ w, A u w = false) : (forcedR A).card = m := by
  unfold forcedR
  rw [Finset.filter_true_of_mem (fun v _ => h v), Finset.card_univ, Fintype.card_fin]

/-- Every row has a one in a column that is not full, every column a one in a row that is not
full, and an induced path `c x a y b z`: then a representing circuit has at least `n + m + 1`
gates. -/
theorem lower_of_p6 {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) (a b c : Fin n) (x y z : Fin m)
    (e1 : A c x = true) (e2 : A a x = true) (e3 : A a y = true) (e4 : A b y = true)
    (e5 : A b z = true) (z1 : A c y = false) (z3 : A a z = false) (z4 : A b x = false)
    (hL : ∀ u, ∃ v, A u v = true ∧ ∃ u', A u' v = false)
    (hR : ∀ v, ∃ u, A u v = true ∧ ∃ w, A u w = false)
    (h : RepSizeAtMost A s) : n + m + 1 ≤ s := by
  by_contra hs
  exact p6_lower A s a b c x y z e1 e2 e3 e4 e5 z1 z3 z4
    (by rw [forcedL_card A hL, forcedR_card A hR]; omega) h

theorem rep_mono {n m : ℕ} {A : Fin n → Fin m → Bool} {s t : ℕ} (h : RepSizeAtMost A s)
    (hst : s ≤ t) : RepSizeAtMost A t := by
  obtain ⟨C, hC, hs, hR⟩ := h
  exact ⟨C, hC, le_trans hs hst, hR⟩

/-! ## The three special-row matrices -/

/-- The matrix of L-meta-19534 and L-meta-19535. -/
def M19534 (n : ℕ) (u v : Fin n) : Bool :=
  decide ((u.val = 0 ∧ 1 ≤ v.val) ∨ (u.val = 1 ∧ v.val = 0) ∨ (2 ≤ u.val ∧ v.val + 2 ≤ n))

/-- The matrix of L-meta-20543 and L-meta-20544. -/
def M20543 (n : ℕ) (u v : Fin n) : Bool :=
  decide ((u.val = 0 ∧ 2 ≤ v.val) ∨ (u.val = 1 ∧ (v.val ≤ 1 ∨ 3 ≤ v.val)) ∨
    (u.val = 2 ∧ v.val ≤ 1) ∨ (3 ≤ u.val ∧ v.val ≤ 2))

/-- The matrix of L-meta-20576 and L-meta-20577. -/
def M20576 (n : ℕ) (u v : Fin n) : Bool :=
  decide ((u.val = 0 ∧ v.val = 2) ∨ (1 ≤ u.val ∧ u.val + 3 ≤ n ∧ v.val ≠ 2) ∨
    (n ≤ u.val + 2 ∧ v.val ≤ 2))

/-- Entries of the three matrices at explicit positions. -/
macro "cell_tac" : tactic => `(tactic| first
  | (simp only [M19534, M20543, M20576, decide_eq_true_eq, decide_eq_false_iff_not]; omega)
  | (simp [M19534, M20543, M20576]; done)
  | (simp [M19534, M20543, M20576] <;> omega))

theorem lower19534 (n s : ℕ) (hn : 3 ≤ n) (h : RepSizeAtMost (M19534 n) s) : 2 * n + 1 ≤ s := by
  have := lower_of_p6 (M19534 n) s ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
    ⟨1, by omega⟩ ⟨n - 1, by omega⟩
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (fun ⟨u, hu⟩ => by
      by_cases h0 : u = 0
      · exact ⟨⟨1, by omega⟩, by cell_tac,
          ⟨1, by omega⟩, by cell_tac⟩
      · exact ⟨⟨0, by omega⟩, by cell_tac,
          ⟨0, by omega⟩, by cell_tac⟩)
    (fun ⟨v, hv⟩ => by
      by_cases h0 : v = 0
      · exact ⟨⟨1, by omega⟩, by cell_tac,
          ⟨1, by omega⟩, by cell_tac⟩
      · exact ⟨⟨0, by omega⟩, by cell_tac,
          ⟨0, by omega⟩, by cell_tac⟩)
    h
  omega

theorem lower20543 (n s : ℕ) (hn : 4 ≤ n) (h : RepSizeAtMost (M20543 n) s) : 2 * n + 1 ≤ s := by
  have := lower_of_p6 (M20543 n) s ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
    ⟨2, by omega⟩ ⟨3, by omega⟩
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (fun ⟨u, hu⟩ => by
      by_cases h0 : u = 0
      · exact ⟨⟨2, by omega⟩, by cell_tac,
          ⟨1, by omega⟩, by cell_tac⟩
      · exact ⟨⟨0, by omega⟩, by cell_tac,
          ⟨0, by omega⟩, by cell_tac⟩)
    (fun ⟨v, hv⟩ => by
      by_cases h0 : v ≤ 1
      · exact ⟨⟨1, by omega⟩, by cell_tac,
          ⟨2, by omega⟩, by cell_tac⟩
      · exact ⟨⟨0, by omega⟩, by cell_tac,
          ⟨0, by omega⟩, by cell_tac⟩)
    h
  omega

theorem lower20576 (n s : ℕ) (hn : 4 ≤ n) (h : RepSizeAtMost (M20576 n) s) : 2 * n + 1 ≤ s := by
  have := lower_of_p6 (M20576 n) s ⟨n - 1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩
    ⟨0, by omega⟩ ⟨3, by omega⟩
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (fun ⟨u, hu⟩ => by
      by_cases h0 : u = 0
      · exact ⟨⟨2, by omega⟩, by cell_tac,
          ⟨1, by omega⟩, by cell_tac⟩
      · exact ⟨⟨0, by omega⟩, by cell_tac,
          ⟨0, by omega⟩, by cell_tac⟩)
    (fun ⟨v, hv⟩ => by
      by_cases h0 : v = 2
      · exact ⟨⟨0, by omega⟩, by cell_tac,
          ⟨0, by omega⟩, by cell_tac⟩
      · exact ⟨⟨1, by omega⟩, by cell_tac,
          ⟨2, by omega⟩, by cell_tac⟩)
    h
  omega

/-! ## Equality: the OR of `N` ANDs -/

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem getD_snoc' (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false =
      if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

/-- Wire values given by `f`: if every gate computes `f` of its wire from `f` of its inputs, all
wires are `f`. -/
theorem spec (f : ℕ → Bool) : ∀ (gs : List Gate) (x : List Bool),
    (∀ i < x.length, x.getD i false = f i) →
    (∀ k (h : k < gs.length), (∀ i ∈ gs[k].inputs, i < x.length + k) ∧
      gs[k].op.eval (gs[k].inputs.map f) = f (x.length + k)) →
    ∀ i < x.length + gs.length, (gs.foldl stp x).getD i false = f i := by
  intro gs
  induction gs with
  | nil => intro x hx _ i hi; exact hx i (by simpa using hi)
  | cons g gs ih =>
    intro x hx hg i hi
    obtain ⟨h1, h2⟩ := hg 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h1 h2
    have hl : (stp x g).length = x.length + 1 := by simp [stp]
    have hx' : ∀ i < (stp x g).length, (stp x g).getD i false = f i := by
      intro i hi
      rw [stp, getD_snoc']
      split_ifs with h3 h4
      · exact hx i h3
      · subst h4; rw [← h2]; congr 1
        exact List.map_congr_left fun j hj => hx j (by have := h1 j hj; omega)
      · omega
    refine ih (stp x g) hx' (fun k hk => ?_) i (by simp at hi; omega)
    obtain ⟨h5, h6⟩ := hg (k + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at h5 h6
    exact ⟨fun j hj => by have := h5 j hj; omega, by rw [h6, hl]; congr 1; omega⟩

/-- Gate `k < N` is `x_k ∧ y_k`; gate `k ≥ N` ORs the previous gate with the AND number
`2 N - 2 - k`. -/
def eqGate (N k : ℕ) : Gate :=
  if k < N then ⟨GateOp.and, [k, N + k]⟩ else ⟨GateOp.or, [2 * N + k - 1, 2 * N + (2 * N - 2 - k)]⟩

/-- The value of wire `w` on the input with row `u` and column `v` on. -/
def eqVal (N u v w : ℕ) : Bool :=
  if w < N then decide (u = w) else if w < 2 * N then decide (v + N = w)
  else if w - 2 * N < N then decide (u = w - 2 * N ∧ v = w - 2 * N)
  else decide (u = v ∧ 2 * N - 2 - (w - 2 * N) ≤ u)

theorem vX (N u v w : ℕ) (h : w < N) : eqVal N u v w = decide (u = w) := by
  simp [eqVal, h]

theorem vY (N u v w : ℕ) (h1 : N ≤ w) (h2 : w < 2 * N) : eqVal N u v w = decide (v + N = w) := by
  simp [eqVal, h2, show ¬ w < N by omega]

theorem vA (N u v k : ℕ) (h : k < N) : eqVal N u v (2 * N + k) = decide (u = k ∧ v = k) := by
  simp [eqVal, h, show ¬ 2 * N + k < N by omega]

theorem vO (N u v k : ℕ) (h : N ≤ k) :
    eqVal N u v (2 * N + k) = decide (u = v ∧ 2 * N - 2 - k ≤ u) := by
  simp [eqVal, show ¬ 2 * N + k < N by omega, show ¬ k < N by omega]

theorem eqGate_ok (N u v k : ℕ) (hN : 1 ≤ N) (hu : u < N) (hv : v < N) (hk : k < 2 * N - 1) :
    (∀ i ∈ (eqGate N k).inputs, i < 2 * N + k) ∧
      (eqGate N k).op.eval ((eqGate N k).inputs.map (eqVal N u v)) = eqVal N u v (2 * N + k) := by
  unfold eqGate
  split_ifs with h1
  · refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · simp only [List.map, GateOp.eval, List.all_cons, List.all_nil, id, Bool.and_true]
      rw [vX N u v k h1, vY N u v (N + k) (by omega) (by omega), vA N u v k h1]
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  · refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    · simp only [List.map, GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false]
      rw [vO N u v k (by omega), vA N u v (2 * N - 2 - k) (by omega)]
      by_cases hkN : k = N
      · rw [show 2 * N + k - 1 = 2 * N + (N - 1) by omega, vA N u v (N - 1) (by omega)]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · rw [show 2 * N + k - 1 = 2 * N + (k - 1) by omega, vO N u v (k - 1) (by omega)]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega

theorem eq_upper (N : ℕ) (hN : 1 ≤ N) :
    RepSizeAtMost (fun u v : Fin N => decide (u = v)) (2 * N - 1) := by
  refine ⟨⟨(List.range (2 * N - 1)).map (eqGate N), 2 * N + (2 * N - 2)⟩, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, -, rfl⟩ := hg
    unfold eqGate
    split_ifs <;> simp
  · intro u v
    have hl : (oneEach u v).length = 2 * N := by
      simp [oneEach]; omega
    have hx : ∀ i < (oneEach u v).length, (oneEach u v).getD i false = eqVal N u v i := by
      intro i hi
      rw [hl] at hi
      apply Bool.eq_iff_iff.2
      simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
        List.getElem?_ofFn, eqVal]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    show (List.foldl stp (oneEach u v) ((List.range (2 * N - 1)).map (eqGate N))).getD
      (2 * N + (2 * N - 2)) false = _
    rw [spec (eqVal N u v) _ _ hx (fun k hk => by
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range, hl]
      exact eqGate_ok N u v k hN u.2 v.2 hk) _ (by simp [hl]; omega)]
    have hu := u.2
    have hv := v.2
    by_cases hN1 : N = 1
    · rw [show 2 * N - 2 = 0 by omega, vA N u v 0 (by omega)]
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
      omega
    · rw [vO N u v (2 * N - 2) (by omega)]
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
      omega

/-! ## L-meta-20543's matrix: a circuit of `2 n + 1` gates

`(x0 ∨ y0 ∨ y1) ∧ (x2 ∨ E)` or `(x1 ∨ y2) ∧ (x0 ∨ y0 ∨ y1 ∨ E)`, where `E` is the OR of rows
`3 .. n-1` and columns `3 .. n-1` (`2 n - 7` gates, shared). Found by exact.py at `n = 4`. -/

/-- The `j`-th literal of the chain `E`: rows `3 .. n-1`, then columns `3 .. n-1`. -/
def lit (n j : ℕ) : ℕ := if j < n - 3 then j + 3 else j + 6

/-- The eight gates after the chain. -/
def tl43 (u v : ℕ) : ℕ → Bool
  | 0 => decide (u = 0 ∨ v = 0)
  | 1 => decide (u = 0 ∨ v ≤ 1)
  | 2 => decide (2 ≤ u ∨ 3 ≤ v)
  | 3 => decide (u = 0 ∨ v ≤ 1 ∨ 3 ≤ u ∨ 3 ≤ v)
  | 4 => decide (u = 1 ∨ v = 2)
  | 5 => decide ((u = 0 ∨ v ≤ 1) ∧ (2 ≤ u ∨ 3 ≤ v))
  | 6 => decide ((u = 1 ∨ v = 2) ∧ (u = 0 ∨ v ≤ 1 ∨ 3 ≤ u ∨ 3 ≤ v))
  | 7 => decide (((u = 0 ∨ v ≤ 1) ∧ (2 ≤ u ∨ 3 ≤ v)) ∨
      ((u = 1 ∨ v = 2) ∧ (u = 0 ∨ v ≤ 1 ∨ 3 ≤ u ∨ 3 ≤ v)))
  | _ => false

/-- The value of gate `k`. -/
def val43 (n u v k : ℕ) : Bool :=
  if k < 2 * n - 7 then decide ((3 ≤ u ∧ u ≤ k + 4) ∨ (3 ≤ v ∧ v + n ≤ k + 7))
  else tl43 u v (k - (2 * n - 7))

/-- The value of wire `w` on the input with row `u` and column `v` on. -/
def f43 (n u v w : ℕ) : Bool :=
  if w < n then decide (u = w) else if w < 2 * n then decide (v + n = w) else val43 n u v (w - 2 * n)

def g43 (n k : ℕ) : Gate :=
  if k < 2 * n - 7 then
    (if k = 0 then ⟨GateOp.or, [lit n 0, lit n 1]⟩ else ⟨GateOp.or, [2 * n + (k - 1), lit n (k + 1)]⟩)
  else if k = 2 * n - 7 then ⟨GateOp.or, [0, n]⟩
  else if k = 2 * n - 7 + 1 then ⟨GateOp.or, [2 * n + (2 * n - 7), n + 1]⟩
  else if k = 2 * n - 7 + 2 then ⟨GateOp.or, [2, 2 * n + (2 * n - 8)]⟩
  else if k = 2 * n - 7 + 3 then ⟨GateOp.or, [2 * n + (2 * n - 7 + 1), 2 * n + (2 * n - 8)]⟩
  else if k = 2 * n - 7 + 4 then ⟨GateOp.or, [1, n + 2]⟩
  else if k = 2 * n - 7 + 5 then ⟨GateOp.and, [2 * n + (2 * n - 7 + 1), 2 * n + (2 * n - 7 + 2)]⟩
  else if k = 2 * n - 7 + 6 then ⟨GateOp.and, [2 * n + (2 * n - 7 + 4), 2 * n + (2 * n - 7 + 3)]⟩
  else ⟨GateOp.or, [2 * n + (2 * n - 7 + 5), 2 * n + (2 * n - 7 + 6)]⟩

theorem hX (n u v w : ℕ) (h : w < n) : f43 n u v w = decide (u = w) := by simp [f43, h]

theorem hY (n u v w : ℕ) (h1 : n ≤ w) (h2 : w < 2 * n) : f43 n u v w = decide (v + n = w) := by
  simp [f43, h2, show ¬ w < n by omega]

theorem hG (n u v k : ℕ) : f43 n u v (2 * n + k) = val43 n u v k := by
  simp [f43, show ¬ 2 * n + k < n by omega]

theorem hC (n u v k : ℕ) (h : k < 2 * n - 7) :
    val43 n u v k = decide ((3 ≤ u ∧ u ≤ k + 4) ∨ (3 ≤ v ∧ v + n ≤ k + 7)) := by
  simp [val43, h]

theorem hT (n u v k j : ℕ) (h : k = 2 * n - 7 + j) : val43 n u v k = tl43 u v j := by
  subst h
  rw [val43, ite_cond_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left]

theorem hL (n u v j : ℕ) (hn : 4 ≤ n) (hj : j ≤ 2 * n - 7) :
    f43 n u v (lit n j) = decide ((j < n - 3 ∧ u = j + 3) ∨ (n - 3 ≤ j ∧ v + n = j + 6)) := by
  unfold lit
  split_ifs with h
  · rw [hX n u v _ (by omega)]; exact decide_eq_decide.2 (by omega)
  · rw [hY n u v _ (by omega) (by omega)]; exact decide_eq_decide.2 (by omega)

macro "fin43" : tactic =>
  `(tactic| ((try simp only [tl43]); apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; first | done | omega))

theorem g43_ok (n u v k : ℕ) (hn : 4 ≤ n) (hu : u < n) (hv : v < n) (hk : k < 2 * n + 1) :
    (∀ i ∈ (g43 n k).inputs, i < 2 * n + k) ∧
      (g43 n k).op.eval ((g43 n k).inputs.map (f43 n u v)) = f43 n u v (2 * n + k) := by
  unfold g43
  split_ifs <;> refine ⟨fun i hi => ?_, ?_⟩
  all_goals first
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl <;> (try simp only [lit]) <;> (try split_ifs) <;> omega)
    | skip
  all_goals simp only [List.map, GateOp.eval, List.any_cons, List.all_cons, List.any_nil,
    List.all_nil, id, Bool.or_false, Bool.and_true, hG]
  all_goals first
    | (rw [hL n u v 0 hn (by omega), hL n u v 1 hn (by omega), hC n u v k (by omega)]; fin43)
    | (rw [hC n u v (k - 1) (by omega), hL n u v (k + 1) hn (by omega), hC n u v k (by omega)];
       fin43)
    | (rw [hX n u v 0 (by omega), hY n u v n (by omega) (by omega), hT n u v k 0 (by omega)]; fin43)
    | (rw [hT n u v (2 * n - 7) 0 (by omega), hY n u v (n + 1) (by omega) (by omega),
        hT n u v k 1 (by omega)]; fin43)
    | (rw [hX n u v 2 (by omega), hC n u v (2 * n - 8) (by omega), hT n u v k 2 (by omega)]; fin43)
    | (rw [hT n u v (2 * n - 7 + 1) 1 rfl, hC n u v (2 * n - 8) (by omega),
        hT n u v k 3 (by omega)]; fin43)
    | (rw [hX n u v 1 (by omega), hY n u v (n + 2) (by omega) (by omega), hT n u v k 4 (by omega)];
       fin43)
    | (rw [hT n u v (2 * n - 7 + 1) 1 rfl, hT n u v (2 * n - 7 + 2) 2 rfl,
        hT n u v k 5 (by omega)]; fin43)
    | (rw [hT n u v (2 * n - 7 + 4) 4 rfl, hT n u v (2 * n - 7 + 3) 3 rfl,
        hT n u v k 6 (by omega)]; fin43)
    | (rw [hT n u v (2 * n - 7 + 5) 5 rfl, hT n u v (2 * n - 7 + 6) 6 rfl,
        hT n u v k 7 (by omega)]; fin43)

theorem up20543 (n : ℕ) (hn : 4 ≤ n) : RepSizeAtMost (M20543 n) (2 * n + 1) := by
  refine ⟨⟨(List.range (2 * n + 1)).map (g43 n), 2 * n + 2 * n⟩, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, -, rfl⟩ := hg
    unfold g43
    split_ifs <;> simp
  · intro u v
    have hl : (oneEach u v).length = 2 * n := by
      simp [oneEach]; omega
    have hx : ∀ i < (oneEach u v).length, (oneEach u v).getD i false = f43 n u v i := by
      intro i hi
      rw [hl] at hi
      apply Bool.eq_iff_iff.2
      simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
        List.getElem?_ofFn, f43]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    show (List.foldl stp (oneEach u v) ((List.range (2 * n + 1)).map (g43 n))).getD
      (2 * n + 2 * n) false = _
    rw [spec (f43 n u v) _ _ hx (fun k hk => by
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range, hl]
      exact g43_ok n u v k hn u.2 v.2 hk) _ (by simp [hl] <;> omega), hG,
      hT n u v (2 * n) 7 (by omega)]
    simp only [tl43, M20543]
    exact decide_eq_decide.2 (by omega)

/-- Equality from L-meta-17183: a `Monotone2` circuit is `FanInTwo`. -/
theorem eq_lower (N s : ℕ) (hN : 2 ≤ N)
    (h : RepSizeAtMost (fun u v : Fin N => decide (u = v)) s) : 2 * N - 1 ≤ s := by
  obtain ⟨C, hC, hs, hR⟩ := h
  have hF : FanInTwo C := fun g hg => by
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
    tauto
  exact le_trans (PEqualNP.Outside.L_meta_17183 N hN C hF hR) hs

/-- Equality from forced reads alone (`RepReads.reads_le`): every row and column is forced. -/
theorem eq_lower_reads (N s : ℕ) (hN : 2 ≤ N)
    (h : RepSizeAtMost (fun u v : Fin N => decide (u = v)) s) : 2 * N - 1 ≤ s := by
  have hr := reads_le _ h
  rw [forcedL_card _ (fun u => ⟨u, by simp, ⟨⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩, by
      simp only [decide_eq_false_iff_not, Fin.ext_iff]
      have := u.2
      by_cases h : u.val + 1 < N
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show u.val + 1 = N by omega, Nat.mod_self]; omega⟩⟩),
    forcedR_card _ (fun v => ⟨v, by simp, ⟨⟨(v.val + 1) % N, Nat.mod_lt _ (by omega)⟩, by
      simp only [decide_eq_false_iff_not, Fin.ext_iff]
      have := v.2
      by_cases h : v.val + 1 < N
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show v.val + 1 = N by omega, Nat.mod_self]; omega⟩⟩)] at hr
  omega

end PEqualNP.SpecialRow

/-! ## The closed statements, in the shape of L-meta-19534 -/

/-- One gate over L-meta-19534. -/
theorem PEqualNP.SpecialRow.L_meta_19534_plus : ∀ n s : ℕ, 3 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ 1 ≤ v.val) ∨ (u.val = 1 ∧ v.val = 0) ∨ (2 ≤ u.val ∧ v.val + 2 ≤ n))) s → 2 * n + 1 ≤ s :=
  fun n s hn h => PEqualNP.SpecialRow.lower19534 n s hn h

/-- With L-meta-19535: exactly `2 n + 1`. -/
theorem PEqualNP.SpecialRow.L_meta_19534_exact : ∀ n s : ℕ, 3 ≤ n → (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ 1 ≤ v.val) ∨ (u.val = 1 ∧ v.val = 0) ∨ (2 ≤ u.val ∧ v.val + 2 ≤ n))) s ↔ 2 * n + 1 ≤ s) :=
  fun n s hn => ⟨PEqualNP.SpecialRow.L_meta_19534_plus n s hn,
    fun hs => PEqualNP.SpecialRow.rep_mono (PEqualNP.Outside.L_meta_19535 n hn) hs⟩

/-- One gate over L-meta-20543 (L-meta-20544 gives `2 n + 2`). -/
theorem PEqualNP.SpecialRow.L_meta_20543_plus : ∀ n s : ℕ, 4 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ 2 ≤ v.val) ∨ (u.val = 1 ∧ (v.val ≤ 1 ∨ 3 ≤ v.val)) ∨ (u.val = 2 ∧ v.val ≤ 1) ∨ (3 ≤ u.val ∧ v.val ≤ 2))) s → 2 * n + 1 ≤ s :=
  fun n s hn h => PEqualNP.SpecialRow.lower20543 n s hn h

/-- A circuit of `2 n + 1` gates for L-meta-20544's matrix (one gate under L-meta-20544). -/
theorem PEqualNP.SpecialRow.L_meta_20544_minus : ∀ n : ℕ, 4 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ 2 ≤ v.val) ∨ (u.val = 1 ∧ (v.val ≤ 1 ∨ 3 ≤ v.val)) ∨ (u.val = 2 ∧ v.val ≤ 1) ∨ (3 ≤ u.val ∧ v.val ≤ 2))) (2 * n + 1) :=
  fun n hn => PEqualNP.SpecialRow.up20543 n hn

/-- With the bound above: exactly `2 n + 1`. -/
theorem PEqualNP.SpecialRow.L_meta_20543_exact : ∀ n s : ℕ, 4 ≤ n → (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ 2 ≤ v.val) ∨ (u.val = 1 ∧ (v.val ≤ 1 ∨ 3 ≤ v.val)) ∨ (u.val = 2 ∧ v.val ≤ 1) ∨ (3 ≤ u.val ∧ v.val ≤ 2))) s ↔ 2 * n + 1 ≤ s) :=
  fun n s hn => ⟨PEqualNP.SpecialRow.L_meta_20543_plus n s hn,
    fun hs => PEqualNP.SpecialRow.rep_mono (PEqualNP.SpecialRow.up20543 n hn) hs⟩

/-- One gate over L-meta-20576. -/
theorem PEqualNP.SpecialRow.L_meta_20576_plus : ∀ n s : ℕ, 4 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ v.val = 2) ∨ (1 ≤ u.val ∧ u.val + 3 ≤ n ∧ v.val ≠ 2) ∨ (n ≤ u.val + 2 ∧ v.val ≤ 2))) s → 2 * n + 1 ≤ s :=
  fun n s hn h => PEqualNP.SpecialRow.lower20576 n s hn h

/-- With L-meta-20577: exactly `2 n + 1`. -/
theorem PEqualNP.SpecialRow.L_meta_20576_exact : ∀ n s : ℕ, 4 ≤ n → (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide ((u.val = 0 ∧ v.val = 2) ∨ (1 ≤ u.val ∧ u.val + 3 ≤ n ∧ v.val ≠ 2) ∨ (n ≤ u.val + 2 ∧ v.val ≤ 2))) s ↔ 2 * n + 1 ≤ s) :=
  fun n s hn => ⟨PEqualNP.SpecialRow.L_meta_20576_plus n s hn,
    fun hs => PEqualNP.SpecialRow.rep_mono (PEqualNP.Outside.L_meta_20577 n hn) hs⟩

/-- Equality on `Fin N`: exactly `2 N - 1` for `N ≥ 2`. -/
theorem PEqualNP.SpecialRow.equality_exact : ∀ N s : ℕ, 2 ≤ N → (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin N => decide (u = v)) s ↔ 2 * N - 1 ≤ s) :=
  fun N s hN => ⟨PEqualNP.SpecialRow.eq_lower N s hN,
    fun hs => PEqualNP.SpecialRow.rep_mono (PEqualNP.SpecialRow.eq_upper N (by omega)) hs⟩

/-- The same circuit is `FanInTwo`: with L-meta-17183, FanInTwo-Rep of equality is `2 N - 1`. -/
theorem PEqualNP.SpecialRow.equality_fanin_upper : ∀ N : ℕ, 1 ≤ N → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2 * N - 1 ∧ PEqualNP.Represents.Represents (fun u v : Fin N => decide (u = v)) C := by
  intro N hN
  obtain ⟨C, hC, hs, hR⟩ := PEqualNP.SpecialRow.eq_upper N hN
  refine ⟨C, fun g hg => ?_, hs, hR⟩
  obtain ⟨h1, h2⟩ := hC g hg
  refine ⟨?_, h2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  tauto
