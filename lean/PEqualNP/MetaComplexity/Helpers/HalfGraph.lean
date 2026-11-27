import PEqualNP.Outside.L_meta_19456
import PEqualNP.Outside.L_meta_19173
import PEqualNP.Outside.L_lib_370

/-!
# Half graphs in the Rep model: check of the FRONTIER "DERIVED" rows

Scratch check file (not a unit, not for posting). It composes merged units only:

* `PEqualNP.Outside.L_meta_19456` (Ferrers lower bound `2n+k-4-a-b`),
* `PEqualNP.Outside.L_meta_19173` (staircase upper bound `3n-6`),
* `PEqualNP.Outside.L_lib_370` (Rep is monotone under injective row/column restriction),

plus, for the sharp strict bound, the public internal lemmas of L-meta-19456
(`inner_lower_bound`, `pullCircuit*`, `wires_mono_except`) and the public `spec` lemma of
L-meta-19173 for the new upper-bound circuit.
-/

namespace PEqualNP.MetaComplexity.HalfGraph

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-! ## 1. Non-strict half graph `v ≤ u`: 3n-6 from 19456 with `t u = u + 1` (k = n, a = 1, b = 1) -/

theorem col_count_succ (n : ℕ) (v : Fin n) :
    (Finset.univ.filter (fun u : Fin n => (v : ℕ) < u.val + 1)).card = n - v.val := by
  have h : Finset.univ.filter (fun u : Fin n => (v : ℕ) < u.val + 1) = Finset.Ici v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
    omega
  rw [h, Fin.card_Ici]

/-- Non-strict half graph, lower bound `3n - 6` (all `n`; vacuous below `n = 3`). -/
theorem halfgraph_lower : ∀ n s : ℕ,
    RepSizeAtMost (fun u v : Fin n => decide (v ≤ u)) s → 3 * n - 6 ≤ s := by
  intro n s hrep
  by_cases hn : n < 3
  · omega
  have hn3 : 3 ≤ n := by omega
  have hA : (fun u v : Fin n => decide (v ≤ u)) =
      (fun u v : Fin n => decide ((v : ℕ) < (fun w : Fin n => w.val + 1) u)) := by
    funext u v
    exact decide_eq_decide.mpr (by simp only [Fin.le_def]; omega)
  rw [hA] at hrep
  have hinj : Function.Injective (fun w : Fin n => w.val + 1) := fun a b h =>
    Fin.ext (by simp only at h; omega)
  have hk : (Finset.univ.image (fun w : Fin n => w.val + 1)).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have ha : (Finset.univ.filter (fun u : Fin n => ∀ u' : Fin n,
      (fun w : Fin n => w.val + 1) u ≤ (fun w : Fin n => w.val + 1) u')).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨⟨0, by omega⟩, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := h ⟨0, by omega⟩
      exact Fin.ext (by simp only at this ⊢; omega)
    · rintro rfl u'
      simp
  have hb : (Finset.univ.filter (fun v : Fin n => ∀ v' : Fin n,
      (Finset.univ.filter (fun u => (v : ℕ) < (fun w : Fin n => w.val + 1) u)).card ≤
      (Finset.univ.filter (fun u => (v' : ℕ) < (fun w : Fin n => w.val + 1) u)).card)).card = 1 := by
    simp only [col_count_succ]
    rw [Finset.card_eq_one]
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := h ⟨n - 1, by omega⟩
      have hv := v.isLt
      exact Fin.ext (by simp only at this ⊢; omega)
    · rintro rfl v'
      have := v'.isLt
      simp only
      omega
  have := PEqualNP.Outside.L_meta_19456 n n 1 1 hn3 (fun w : Fin n => w.val + 1)
    (fun u => ⟨by simp, by have := u.isLt; omega⟩)
    ⟨⟨n - 1, by omega⟩, by simp only; omega⟩ hk ha hb s hrep
  omega

/-- Same bound in the staircase encoding of L-meta-19173 (`u + v ≤ n - 1`), via `Fin.rev`
and L-lib-370. -/
theorem staircase_lower : ∀ n s : ℕ,
    RepSizeAtMost (fun u v : Fin n => decide ((u : ℕ) + (v : ℕ) ≤ n - 1)) s → 3 * n - 6 ≤ s := by
  intro n s hrep
  have h := PEqualNP.Outside.L_lib_370 n n n n s _ Fin.rev id Fin.rev_injective
    Function.injective_id hrep
  have hfun : (fun u v : Fin n => decide (v ≤ u)) =
      (fun u v => (fun u v : Fin n => decide ((u : ℕ) + (v : ℕ) ≤ n - 1)) (Fin.rev u) (id v)) := by
    funext u v
    apply decide_eq_decide.mpr
    have := u.isLt
    have := v.isLt
    simp only [Fin.val_rev, id, Fin.le_def]
    omega
  apply halfgraph_lower n s
  rw [hfun]
  exact h

/-- Exactness of the staircase: L-meta-19173 upper bound matches. -/
theorem staircase_exact (n : ℕ) (hn : 3 ≤ n) :
    RepSizeAtMost (fun u v : Fin n => decide ((u : ℕ) + (v : ℕ) ≤ n - 1)) (3 * n - 6) ∧
    ∀ s, RepSizeAtMost (fun u v : Fin n => decide ((u : ℕ) + (v : ℕ) ≤ n - 1)) s →
      3 * n - 6 ≤ s :=
  ⟨PEqualNP.Outside.L_meta_19173 n hn, staircase_lower n⟩

/-- Exactness of the non-strict half graph `v ≤ u` (upper bound: 19173 through `Fin.rev`). -/
theorem halfgraph_exact (n : ℕ) (hn : 3 ≤ n) :
    RepSizeAtMost (fun u v : Fin n => decide (v ≤ u)) (3 * n - 6) ∧
    ∀ s, RepSizeAtMost (fun u v : Fin n => decide (v ≤ u)) s → 3 * n - 6 ≤ s := by
  refine ⟨?_, halfgraph_lower n⟩
  have h := PEqualNP.Outside.L_lib_370 n n n n (3 * n - 6) _ Fin.rev id Fin.rev_injective
    Function.injective_id (PEqualNP.Outside.L_meta_19173 n hn)
  have hfun : (fun u v : Fin n => decide (v ≤ u)) =
      (fun u v => (fun u v : Fin n => decide ((u : ℕ) + (v : ℕ) ≤ n - 1)) (Fin.rev u) (id v)) := by
    funext u v
    apply decide_eq_decide.mpr
    have := u.isLt
    have := v.isLt
    simp only [Fin.val_rev, id, Fin.le_def]
    omega
  rw [hfun]
  exact h

/-! ## 2. Strict half graph `u < v` (the encoding of L-meta-7147) -/

/-- The FRONTIER "DERIVED 3n-9": the strict half graph on `n` contains the staircase on `n - 1`
(rows `0..n-2`, columns `n-1-j`) as an injective sub-matrix. Top-level units only. -/
theorem halfgraph_strict_lower : ∀ n s : ℕ,
    RepSizeAtMost (fun u v : Fin n => decide (u < v)) s → 3 * n - 9 ≤ s := by
  intro n s hrep
  cases n with
  | zero => omega
  | succ m =>
    have he : Function.Injective (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 1))) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    have hf : Function.Injective (fun j : Fin m => (⟨m - j.val, by omega⟩ : Fin (m + 1))) :=
      fun a b h => Fin.ext (by
        have hv : m - a.val = m - b.val := congrArg Fin.val h
        have := a.isLt
        have := b.isLt
        omega)
    have h := PEqualNP.Outside.L_lib_370 (m + 1) (m + 1) m m s _ _ _ he hf hrep
    have hfun : (fun u v : Fin m => decide ((u : ℕ) + (v : ℕ) ≤ m - 1)) =
        (fun u v => (fun u v : Fin (m + 1) => decide (u < v))
          (⟨u.val, by omega⟩ : Fin (m + 1)) (⟨m - v.val, by omega⟩ : Fin (m + 1))) := by
      funext u v
      apply decide_eq_decide.mpr
      have := u.isLt
      have := v.isLt
      simp only [Fin.mk_lt_mk]
      omega
    have h' : RepSizeAtMost (fun u v : Fin m => decide ((u : ℕ) + (v : ℕ) ≤ m - 1)) s := by
      rw [hfun]; exact h
    have := staircase_lower m s h'
    omega

open PEqualNP.Outside.L_meta_19456 in
/-- Sharp strict lower bound `3n - 5`: a Rep circuit for `u < v` on `n = m + 1` pulls back to a
circuit for Inner_m of L-meta-19456 (rows `u = m - u'`, columns `v = m - v'`; the zero row
`u = m` and zero column `v = 0` become the absent wires), whose lower bound is `3m - 2`. -/
theorem halfgraph_strict_lower_sharp : ∀ n s : ℕ,
    RepSizeAtMost (fun u v : Fin n => decide (u < v)) s → 3 * n ≤ s + 5 := by
  intro n s hrep
  rcases hrep with ⟨C, hM, hS, hR⟩
  cases n with
  | zero => omega
  | succ m =>
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · omega
  let selU : Fin m → Fin (m + 1) := fun r => ⟨m - 1 - r.val, by omega⟩
  let selV : Fin m → Fin (m + 1) := fun c => ⟨m - c.val, by omega⟩
  have hselU : Function.Injective selU := fun a b h => Fin.ext (by
    have hv : m - 1 - a.val = m - 1 - b.val := congrArg Fin.val h
    have := a.isLt
    have := b.isLt
    omega)
  have hselV : Function.Injective selV := fun a b h => Fin.ext (by
    have hv : m - a.val = m - b.val := congrArg Fin.val h
    have := a.isLt
    have := b.isLt
    omega)
  let C' := pullCircuit (m + 1) m selU selV C
  have hM' : Monotone2 C' := pullCircuit_mono (m + 1) m selU selV C hM
  have hsz' : C'.size = C.size := pullCircuit_size (m + 1) m selU selV C
  have hComp : ComputesInner m C' := by
    intro u' v'
    have hu'lt := u'.isLt
    have hv'lt := v'.isLt
    let u : Fin (m + 1) := ⟨m - u'.val, by omega⟩
    let v : Fin (m + 1) := ⟨m - v'.val, by omega⟩
    have hCuv : C.eval (oneEach u v) = decide (v'.val < u'.val) := by
      rw [hR u v]
      apply decide_eq_decide.mpr
      simp only [u, v, Fin.mk_lt_mk]
      omega
    let x0 : List Bool := (List.range (2 * (m + 1))).map fun w =>
      if w = m ∨ w = m + 1 then false else (oneEach u v).getD w false
    have hx0_len : x0.length = 2 * (m + 1) := by simp [x0]
    have hx0_getD : ∀ w < 2 * (m + 1), x0.getD w false =
        if w = m ∨ w = m + 1 then false else (oneEach u v).getD w false := by
      intro w hw
      simp [x0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
    have hmu : ∀ r : Fin m, x0.getD (selU r).val false = decide (u'.val = r.val + 1) := by
      intro r
      have hr := r.isLt
      have hsel : (selU r).val = m - 1 - r.val := rfl
      rw [hx0_getD _ (by omega), if_neg (by omega), oneEach_getD_u u v _ (by omega)]
      apply decide_eq_decide.mpr
      simp only [u]
      omega
    have hmv : ∀ c : Fin m, x0.getD ((m + 1) + (selV c).val) false = decide (v'.val = c.val) := by
      intro c
      have hc := c.isLt
      have hsel : (selV c).val = m - c.val := rfl
      rw [hx0_getD _ (by omega), if_neg (by omega), oneEach_getD_v u v _ (by omega)]
      apply decide_eq_decide.mpr
      simp only [v]
      omega
    have hzr : ∀ w < 2 * (m + 1), (∀ r : Fin m, (selU r).val ≠ w) →
        (∀ c : Fin m, (m + 1) + (selV c).val ≠ w) → x0.getD w false = false := by
      intro w hw h1 h2
      rw [hx0_getD w hw]
      by_cases hw' : w = m ∨ w = m + 1
      · rw [if_pos hw']
      · exfalso
        by_cases hlt : w < m
        · exact h1 ⟨m - 1 - w, by omega⟩ (by simp only [selU]; omega)
        · exact h2 ⟨2 * m + 1 - w, by omega⟩ (by simp only [selV]; omega)
    have hpull : C'.eval (innerInput m u' v') = C.eval x0 := by
      unfold Circuit.eval
      by_cases hout : C.output < 2 * (m + 1) + C.size
      · exact pullCircuit_wires_eq (m + 1) m selU selV hselU hselV C u' v' x0 hx0_len hmu hmv hzr
          C.output hout
      · change (C'.wires (innerInput m u' v')).getD (pullMap (m + 1) m selU selV C.size C.output)
            false = (C.wires x0).getD C.output false
        have hpm_ge : 2 * m + C'.size ≤ pullMap (m + 1) m selU selV C.size C.output := by
          unfold pullMap
          simp only [show ¬ C.output < 2 * (m + 1) by omega, ite_false]
          omega
        rw [wires_getD_ge C' _ _ (by rw [innerInput_length]; omega),
          wires_getD_ge C _ _ (by rw [hx0_len]; omega)]
    rw [hpull]
    by_cases hvu : v'.val < u'.val
    · have hx0_eq : x0 = oneEach u v := by
        apply List.ext_getElem (by rw [hx0_len, oneEach_length])
        intro i h1 h2
        have hi : i < 2 * (m + 1) := by omega
        have hg1 : x0.getD i false = x0[i]'h1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        have hg2 : (oneEach u v).getD i false = (oneEach u v)[i]'h2 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rw [← hg1, ← hg2, hx0_getD i hi]
        split
        · next hw =>
          rcases hw with rfl | rfl
          · rw [oneEach_getD_u u v i (by omega)]
            symm
            apply decide_eq_false
            simp only [u]
            omega
          · have h0 := oneEach_getD_v u v 0 (by omega)
            simp only [Nat.add_zero] at h0
            rw [h0]
            symm
            apply decide_eq_false
            simp only [v]
            omega
        · rfl
      rw [hx0_eq, hCuv]
    · rw [decide_eq_false hvu] at hCuv ⊢
      have hle := wires_mono_except C hM x0 (oneEach u v) (by rw [hx0_len, oneEach_length])
        (fun _ => False)
        (fun i hi _ htr => by
          rw [hx0_len] at hi
          rw [hx0_getD i hi] at htr
          split at htr
          · cases htr
          · exact htr)
        (fun _ _ ⟨_, _, hf⟩ => hf.elim) C.output (fun h => h)
      cases h : C.eval x0 with
      | false => rfl
      | true =>
        unfold Circuit.eval at h hCuv
        rw [hle h] at hCuv
        cases hCuv
  have hlb := inner_lower_bound m hm C' hM' hComp
  omega

/-! ## 3. Strict half graph upper bound `3n - 5` (new circuit, Horner form)

`F_1 = x_0 ∧ y_1`; for `v = 2..n-1`: `P_{v-1} = P_{v-2} ∨ x_{v-1}` (`P_0 = x_0`),
`T_v = F_{v-1} ∨ y_v`, `F_v = T_v ∧ P_{v-1}`; output `F_{n-1}`. Gate `0` is `F_1`; gates
`1+3j, 2+3j, 3+3j` are `P_{j+1}, T_{j+2}, F_{j+2}`. -/

namespace StrictUpper

open PEqualNP.Outside.L_meta_19173_aux

def sval (u v k : ℕ) : Bool :=
  if k % 3 = 0 then decide (u < v ∧ v ≤ k / 3 + 1)
  else if k % 3 = 1 then decide (u ≤ (k + 2) / 3)
  else decide ((u < v ∧ v ≤ (k + 1) / 3) ∨ v = (k + 4) / 3)

def sf (n u v w : ℕ) : Bool :=
  if w < n then decide (u = w) else if w < 2 * n then decide (v + n = w)
  else sval u v (w - 2 * n)

def sgate (n k : ℕ) : Gate :=
  if k = 0 then ⟨GateOp.and, [0, n + 1]⟩
  else if k % 3 = 1 then ⟨GateOp.or, [if k = 1 then 0 else 2 * n + (k - 3), (k + 2) / 3]⟩
  else if k % 3 = 2 then ⟨GateOp.or, [2 * n + (k - 2), n + (k + 4) / 3]⟩
  else ⟨GateOp.and, [2 * n + (k - 1), 2 * n + (k - 2)]⟩

theorem s0 (u v k : ℕ) (h : k % 3 = 0) : sval u v k = decide (u < v ∧ v ≤ k / 3 + 1) := by
  simp [sval, h]

theorem s1 (u v k : ℕ) (h : k % 3 = 1) : sval u v k = decide (u ≤ (k + 2) / 3) := by
  simp [sval, h]

theorem s2 (u v k : ℕ) (h : k % 3 = 2) :
    sval u v k = decide ((u < v ∧ v ≤ (k + 1) / 3) ∨ v = (k + 4) / 3) := by
  simp [sval, h]

theorem sfX (n u v w : ℕ) (h : w < n) : sf n u v w = decide (u = w) := by simp [sf, h]

theorem sfY (n u v w : ℕ) (h1 : n ≤ w) (h2 : w < 2 * n) : sf n u v w = decide (v + n = w) := by
  simp [sf, h2, show ¬ w < n by omega]

theorem sfG (n u v k : ℕ) : sf n u v (2 * n + k) = sval u v k := by
  simp [sf, show ¬ 2 * n + k < n by omega]

theorem sgate_ok (n u v k : ℕ) (hn : 2 ≤ n) (hk : k < 3 * n - 5) :
    (∀ i ∈ (sgate n k).inputs, i < 2 * n + k) ∧
      (sgate n k).op.eval ((sgate n k).inputs.map (sf n u v)) = sf n u v (2 * n + k) := by
  unfold sgate
  split_ifs with h0 h1 h1' h2 <;> refine ⟨by simp; omega, ?_⟩ <;>
    simp only [List.map, GateOp.eval, List.any_cons, List.all_cons, List.any_nil, List.all_nil, id,
      Bool.or_false, Bool.and_true, sfG]
  · rw [sfX n u v 0 (by omega), sfY n u v (n + 1) (by omega) (by omega), s0 u v k (by omega)]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [sfX n u v 0 (by omega), sfX n u v ((k + 2) / 3) (by omega), s1 u v k h1]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · rw [s1 u v (k - 3) (by omega), sfX n u v ((k + 2) / 3) (by omega), s1 u v k h1]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · rw [s0 u v (k - 2) (by omega), sfY n u v (n + (k + 4) / 3) (by omega) (by omega),
      s2 u v k h2]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [s2 u v (k - 1) (by omega), s1 u v (k - 2) (by omega), s0 u v k (by omega)]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

end StrictUpper

open StrictUpper PEqualNP.Outside.L_meta_19173_aux in
/-- Strict half graph upper bound `3n - 5` (`n ≥ 2`). -/
theorem halfgraph_strict_upper : ∀ n : ℕ, 2 ≤ n →
    RepSizeAtMost (fun u v : Fin n => decide (u < v)) (3 * n - 5) := by
  intro n hn
  refine ⟨⟨(List.range (3 * n - 5)).map (sgate n), 2 * n + (3 * n - 6)⟩, ?_,
    by simp [Circuit.size], ?_⟩
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, -, rfl⟩ := hg
    unfold sgate
    split_ifs <;> simp
  · intro u v
    have hl : (oneEach u v).length = 2 * n := by
      simp [oneEach]; omega
    have hx : ∀ i < (oneEach u v).length, (oneEach u v).getD i false = sf n u v i := by
      intro i hi
      rw [hl] at hi
      apply Bool.eq_iff_iff.2
      simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append,
        List.length_ofFn, List.getElem?_ofFn, sf, sval]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    show (List.foldl stp (oneEach u v) ((List.range (3 * n - 5)).map (sgate n))).getD
      (2 * n + (3 * n - 6)) false = decide (u < v)
    rw [spec (sf n u v) _ _ hx (fun k hk => by
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range, hl]
      exact sgate_ok n u v k hn hk) _ (by simp [hl]; omega), sfG, s0 _ _ _ (by omega)]
    have := v.isLt
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Fin.lt_def]
    omega

/-- Strict half graph `u < v` is exactly `3n - 5` for `n ≥ 2`. -/
theorem halfgraph_strict_exact (n : ℕ) (hn : 2 ≤ n) :
    RepSizeAtMost (fun u v : Fin n => decide (u < v)) (3 * n - 5) ∧
    ∀ s, RepSizeAtMost (fun u v : Fin n => decide (u < v)) s → 3 * n - 5 ≤ s :=
  ⟨halfgraph_strict_upper n hn, fun s h => by have := halfgraph_strict_lower_sharp n s h; omega⟩

end PEqualNP.MetaComplexity.HalfGraph

