import PEqualNP.Defs
import PEqualNP.Outside.L_meta_18507
import PEqualNP.Outside.L_meta_18508
import PEqualNP.Outside.L_meta_10393
import PEqualNP.Outside.L_meta_10395
import PEqualNP.Outside.L_meta_18153
import PEqualNP.Outside.L_meta_18183
import PEqualNP.Outside.L_meta_19546

/-!
# Crown lower bounds by composing merged units

The crown on `n + n` vertices is `fun u v : Fin n => decide (u ≠ v)`.

* `L_meta_18508`: a monotone representation of the crown with `s` gates gives a `Monotone2`
  circuit with at most `s - n` gates on `n` inputs, `true` on weight 2 and `false` on weight ≤ 1.
* New here (`th2_extend`): such a circuit is right on every input. Weight ≥ 2 inputs sit above a
  weight-2 input, and AND/OR circuits are monotone.
* `Monotone2 ⊆ FanInTwo`, so it is a `HasCircuitSize` witness for "at least 2 of n".
* `L_meta_10395` (no 12-gate circuit for n = 6) and `L_meta_10393` (no 15-gate circuit for n = 7)
  then give crown_6 ≥ 19 and crown_7 ≥ 23.
* `L_meta_18153` (crown_{n+1} at s + 3 gives crown_n at s) lifts crown_7 ≥ 23 to 3n + 2 for n ≥ 7,
  with the same induction as `L_meta_18487`.
* `L_meta_18183` (r = 2, c = 3) and `L_meta_19546` give the matching upper bounds 19 and 23.
-/

namespace PEqualNP.MetaComplexity.CrownComposed

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-! ## Monotonicity of AND/OR circuits -/

/-- One gate step of the fold inside `Circuit.wires`. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- Pointwise order on Bool lists read through `getD`. -/
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem gate_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact gate_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

/-- A `Monotone2` circuit is monotone on inputs of equal length. -/
theorem eval_mono (C : Circuit) (hC : Monotone2 C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) (ha : C.eval a = true) : C.eval b = true := by
  have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have h1 := (hC g hg).1
    simpa using h1
  exact fold_mono C.gates hgs a b hl h C.output ha

theorem ofFn_get {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

theorem ofFn_le {n : ℕ} (x y : Fin n → Bool) (h : ∀ i, x i = true → y i = true) :
    LeL (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · rw [ofFn_get x i hin] at hi
    rw [ofFn_get y i hin]
    exact h _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

/-! ## Weight-2 promise ⇒ threshold 2 everywhere -/

/-- The input with exactly bits `u` and `v` on. -/
def pairPt {n : ℕ} (u v : Fin n) : Fin n → Bool := fun i => decide (i = u ∨ i = v)

theorem pairPt_count {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (List.ofFn (pairPt u v)).count true = 2 := by
  rw [List.count_ofFn]
  convert Finset.card_pair huv using 2
  ext i
  simp [pairPt]

/-- A `Monotone2` circuit that is `true` on weight 2 and `false` on weight ≤ 1 computes
"at least 2 of n" on every input. -/
theorem th2_extend {n : ℕ} (C : Circuit) (hC : Monotone2 C)
    (hpos : ∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true)
    (hneg : ∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false)
    (x : Fin n → Bool) : C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true) := by
  by_cases h : 2 ≤ (List.ofFn x).count true
  · rw [decide_eq_true h]
    rw [List.count_ofFn] at h
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    refine eval_mono C hC (List.ofFn (pairPt u v)) (List.ofFn x) (by simp) ?_
      (hpos _ (pairPt_count huv))
    apply ofFn_le
    intro i hi
    have hi' : i = u ∨ i = v := by simpa [pairPt] using hi
    rcases hi' with rfl | rfl
    · exact hu
    · exact hv
  · rw [decide_eq_false h]
    exact hneg x (by omega)

theorem fanInTwo_of_monotone2 (C : Circuit) (hC : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨h1, h2⟩ := hC g hg
  refine ⟨?_, h2⟩
  have h3 : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using h1
  rcases h3 with h | h <;> simp [h]

/-- L-meta-18508 + `th2_extend`: a crown representation with `s` gates gives a fan-in-2 circuit
for "at least 2 of n" with at most `s - n` gates. -/
theorem crown_to_th2 (n s t : ℕ) (hn : 2 ≤ n) (hst : s ≤ t + n)
    (h : RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s) :
    HasCircuitSize n (fun x : Fin n → Bool => decide (2 ≤ ((List.ofFn x).count true))) t := by
  obtain ⟨C, hC, hsize, hpos, hneg⟩ := PEqualNP.Outside.L_meta_18508 n s hn h
  exact ⟨C, fanInTwo_of_monotone2 C hC, by omega, th2_extend C hC hpos hneg⟩

/-! ## The bounds -/

/-- crown_6 ≥ 19 (improves L-meta-18186, which gives 18). Uses 18508 and 10395. -/
theorem crown6_ge19 : ∀ s : ℕ,
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 6 => decide (u ≠ v)) s → 19 ≤ s := by
  intro s h
  by_contra hlt
  exact PEqualNP.Outside.L_meta_10395 (crown_to_th2 6 s 12 (by norm_num) (by omega) h)

/-- crown_7 ≥ 23 (improves L-meta-18242, which gives 22). Uses 18508 and 10393. -/
theorem crown7_ge23 : ∀ s : ℕ,
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 7 => decide (u ≠ v)) s → 23 ≤ s := by
  intro s h
  by_contra hlt
  exact PEqualNP.Outside.L_meta_10393 (crown_to_th2 7 s 15 (by norm_num) (by omega) h)

theorem crown6_lower : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 6 => decide (u ≠ v)) 18 :=
  fun h => absurd (crown6_ge19 18 h) (by norm_num)

theorem crown7_lower : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 7 => decide (u ≠ v)) 22 :=
  fun h => absurd (crown7_ge23 22 h) (by norm_num)

/-- crown_n ≥ 3n + 2 for n ≥ 7 (improves L-meta-18487, which gives 3n + 1). Same statement shape
and induction as 18487, with base `crown7_ge23` and step L-meta-18153. -/
theorem crown_lower_3n2 : (∀ n s : ℕ, 7 ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + 2 ≤ s) := by
  intro n s hn
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    intro h
    have h23 := crown7_ge23 s h
    omega
  | succ m hm ih =>
    intro h
    obtain ⟨C, hC, hs, hr⟩ := h
    have h3 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m + 1) => decide (u ≠ v))
        ((max s 3 - 3) + 3) := ⟨C, hC, by omega, hr⟩
    have hm' := ih _ (PEqualNP.Outside.L_meta_18153 m _ h3)
    omega

/-! ## Exact values with the merged upper bounds -/

/-- crown_6 ≤ 19: L-meta-18183 at r = 2, c = 3 (3·6 + 2·5 − 9 = 19). -/
theorem crown6_upper : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 6 => decide (u ≠ v)) 19 :=
  PEqualNP.Outside.L_meta_18183 2 3 (by norm_num) (by norm_num)

/-- crown_7 ≤ 23: L-meta-19546. -/
theorem crown7_upper : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 7 => decide (u ≠ v)) 23 :=
  PEqualNP.Outside.L_meta_19546

theorem repSize_crown6 : PEqualNP.Represents.repSize (fun u v : Fin 6 => decide (u ≠ v)) = 19 := by
  unfold PEqualNP.Represents.repSize
  apply le_antisymm
  · exact sInf_le ⟨19, by norm_num, crown6_upper⟩
  · apply le_sInf
    rintro b ⟨k, rfl, hk⟩
    exact_mod_cast crown6_ge19 k hk

theorem repSize_crown7 : PEqualNP.Represents.repSize (fun u v : Fin 7 => decide (u ≠ v)) = 23 := by
  unfold PEqualNP.Represents.repSize
  apply le_antisymm
  · exact sInf_le ⟨23, by norm_num, crown7_upper⟩
  · apply le_sInf
    rintro b ⟨k, rfl, hk⟩
    exact_mod_cast crown7_ge23 k hk

/-! ## Crown size and threshold-2 size -/

theorem singlePt_count {n : ℕ} (a : Fin n) :
    (List.ofFn fun i : Fin n => decide (i = a)).count true = 1 := by
  rw [List.count_ofFn]
  convert Finset.card_singleton a using 2
  ext i
  simp

/-- Star(crown_n) = n + (monotone size of threshold-2 on n inputs). → is L-meta-18508 with
`th2_extend`; ← is L-meta-18507 with `H a b = decide (a ≠ b)` and `π = Equiv.refl`. -/
theorem crown_iff_th2 : ∀ n s : ℕ, 2 ≤ n →
    (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) (n + s) ↔
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ s ∧
        ∀ x : Fin n → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) := by
  intro n s hn
  constructor
  · intro h
    obtain ⟨C, hC, hsize, hpos, hneg⟩ := PEqualNP.Outside.L_meta_18508 n (n + s) hn h
    exact ⟨C, hC, by omega, th2_extend C hC hpos hneg⟩
  · rintro ⟨C, hC, hsize, hth⟩
    have one : ∀ a : Fin n, C.eval (List.ofFn fun i : Fin n => decide (i = a)) = false := by
      intro a
      rw [hth, singlePt_count]
      decide
    have two : ∀ a b : Fin n, a ≠ b →
        C.eval (List.ofFn fun i : Fin n => decide (i = a ∨ i = b)) = decide (a ≠ b) := by
      intro a b hab
      have h2 := pairPt_count hab
      unfold pairPt at h2
      rw [hth, h2, decide_eq_true hab]
      decide
    exact PEqualNP.Outside.L_meta_18507 n s (fun a b => decide (a ≠ b)) (Equiv.refl _)
      (fun a b => by simp [eq_comm]) (fun a => by simp) ⟨C, hC, hsize, one, two⟩

end PEqualNP.MetaComplexity.CrownComposed

