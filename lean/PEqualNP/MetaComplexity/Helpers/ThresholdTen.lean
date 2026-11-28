import PEqualNP.MetaComplexity.Helpers.ThresholdEight
import PEqualNP.MetaComplexity.Helpers.ThresholdEightCor
import PEqualNP.MetaComplexity.Helpers.CrownComposed
import PEqualNP.Outside.L_meta_10393
import PEqualNP.Outside.L_meta_18508
import PEqualNP.Outside.L_meta_18262

/-!
# Monotone "at least 2 of 10" needs 24 gates; the 10 x 10 crown has representation size 34

The monotone step of merged L-meta-10393 and of `ThresholdEight`, one more size up (9 -> 10 inputs).

* `UCC`: a monotone UC run (the derivation format of L-meta-10393) gives a `Monotone2` circuit of at most the same
  size (generic in the number of inputs), and a monotone function right on weights <= 2 is "at least 2" on every
  input. With `ThresholdEightCor.m9_lower` (M(9) >= 21) this is the UC-form base `Nine.nineLower`.
* `Ten`: restriction of one input, transfer to nine inputs, single-use elimination, induction `GS10`.
  A 23-gate circuit reads each input at most twice (23 - 21 = 2).
* When every input is read exactly twice there are 20 leaf reads and 4 excess shared reads, so `Extract.extract4`
  produces four shared subformulas H, G, K, L (fan-out up to 5 is encoded through copies), each read at most twice.
* `Pack.fourShare`: packing over the 16 patterns (a, b, c, d) with base-dependent widths `wb`. An input type is
  possible only if every active pattern passes the Hall test `feas`. Rooms sum to 154, each input carries mass
  >= 16, and 10 * 16 = 160 > 154.
-/

namespace PNPFork.ThresholdTen
open PEqualNP.Outside.L_meta_10393_aux
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound.Leaf5459

/-! ## UC runs to circuits, generic in the number of inputs -/
namespace UCC
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def zFn {n : ℕ} : BFn n := fun _ => false
def MonoFn {n : ℕ} (w : BFn n) : Prop :=
  ∀ p q : Fin n → Bool, (∀ i, p i = true → q i = true) → w p = true → w q = true
def gvn {n : ℕ} (g : Gate) (W : List (BFn n)) : BFn n :=
  fun x => g.op.eval (g.inputs.map fun i => (W.getD i zFn) x)
def wiresFn {n : ℕ} : List Gate → List (BFn n) → List (BFn n)
  | [], W => W
  | g :: gs, W => wiresFn gs (W ++ [gvn g W])
theorem getD_map_x {n : ℕ} (W : List (BFn n)) (i : ℕ) (x : Fin n → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zFn) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl
theorem wires_eq {n : ℕ} (x : Fin n → Bool) : ∀ (gs : List Gate) (W : List (BFn n)),
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (W.map fun w => w x) = (wiresFn gs W).map fun w => w x
  | [], W => rfl
  | g :: gs, W => by
    simp only [List.foldl_cons, wiresFn]
    rw [← wires_eq x gs (W ++ [gvn g W])]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, gvn, getD_map_x]
theorem idx_of_mem {n : ℕ} {W : List (BFn n)} {w : BFn n} (h : w ∈ W) : ∃ i, W.getD i zFn = w := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e]; rfl⟩
def opOf (k : Fin 4) : GateOp := if k = 0 then GateOp.and else GateOp.or

section
variable {n : ℕ} (G : Fin 4 → BFn n → BFn n → BFn n)
  (hG : ∀ k a b x, G k a b x = zeroGate k (a x) (b x))
include hG

theorem gate_eval (k : Fin 4) (hk : MonoA k) (W : List (BFn n)) (ia ib : ℕ) (a b : BFn n)
    (ha : W.getD ia zFn = a) (hb : W.getD ib zFn = b) :
    gvn ⟨opOf k, [ia, ib]⟩ W = G k a b := by
  funext x
  rw [hG]
  simp only [gvn, List.map_cons, List.map_nil, ha, hb]
  rcases mono_cases k hk with rfl | rfl <;> simp [opOf, GateOp.eval, zeroGate]

theorem uc_wires : ∀ (t : ℕ) (S : BFn n → Prop) (f : BFn n), UC G MonoA t S f →
    ∀ W : List (BFn n), (∀ w, S w → w ∈ W) →
    ∃ gs : List Gate, gs.length ≤ t ∧
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      f ∈ wiresFn gs W
  | 0, S, f, hu, W, hW => ⟨[], le_rfl, by simp, hW f hu⟩
  | t + 1, S, f, hu, W, hW => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · obtain ⟨gs, hl, hok, hm⟩ := uc_wires t S f hu W hW
      exact ⟨gs, by omega, hok, hm⟩
    · obtain ⟨ia, hia⟩ := idx_of_mem (hW a ha)
      obtain ⟨ib, hib⟩ := idx_of_mem (hW b hb)
      have he := gate_eval G hG k hk W ia ib a b hia hib
      obtain ⟨gs, hl, hok, hm⟩ := uc_wires t _ f hu (W ++ [gvn ⟨opOf k, [ia, ib]⟩ W]) (by
        rintro w (rfl | hw)
        · rw [he]; simp
        · exact List.mem_append_left _ (hW w hw))
      refine ⟨⟨opOf k, [ia, ib]⟩ :: gs, by simp; omega, ?_, hm⟩
      intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · refine ⟨?_, by simp⟩
        rcases mono_cases k hk with rfl | rfl <;> simp [opOf]
      · exact hok g' hg'

/-- A monotone UC run with `t` steps from the inputs is a `Monotone2` circuit with at most `t` gates. -/
theorem uc_circuit (var : Fin n → BFn n) (hv : ∀ i x, var i x = x i) {t : ℕ} {f : BFn n}
    (hu : UC G MonoA t (fun w => ∃ i, w = var i) f) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ t ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  obtain ⟨gs, hl, hok, hm⟩ := uc_wires G hG t _ f hu (List.ofFn var) (by
    rintro w ⟨i, rfl⟩
    exact List.mem_ofFn.mpr ⟨i, rfl⟩)
  obtain ⟨o, ho⟩ := idx_of_mem hm
  refine ⟨⟨gs, o⟩, hok, hl, fun x => ?_⟩
  have e : (List.ofFn var).map (fun w => w x) = List.ofFn x := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => hv i x)
  simp only [Circuit.eval, Circuit.wires]
  rw [← e, wires_eq x gs (List.ofFn var), getD_map_x, ho]

theorem uc_mono : ∀ m (S : BFn n → Prop) f, (∀ w, S w → MonoFn w) →
    UC G MonoA m S f → MonoFn f
  | 0, _, f, hs, h => hs f h
  | m + 1, S, f, hs, h => by
    rcases h with ho | ⟨k, a, b, hk, ha, hb, ho⟩
    · exact uc_mono m S f hs ho
    · refine uc_mono m _ f ?_ ho
      rintro w (rfl | hw)
      · intro x y hxy hx
        rw [hG] at hx ⊢
        rcases mono_cases k hk with rfl | rfl
        · have e : ∀ u v : Bool, zeroGate 0 u v = (u && v) := by decide
          rw [e] at hx ⊢
          simp only [Bool.and_eq_true] at hx ⊢
          exact ⟨hs _ ha x y hxy hx.1, hs _ hb x y hxy hx.2⟩
        · have e : ∀ u v : Bool, zeroGate 1 u v = (u || v) := by decide
          rw [e] at hx ⊢
          simp only [Bool.or_eq_true] at hx ⊢
          exact hx.imp (hs _ ha x y hxy) (hs _ hb x y hxy)
      · exact hs _ hw
end

/-- A monotone function that is `false` on weight 1 and `true` on weight 2 is "at least 2" everywhere. -/
theorem thr_target {n : ℕ} (f : BFn n) (mono : MonoFn f) (h1 : ∀ i, f (singleInput i) = false)
    (h2 : ∀ i j, i ≠ j → f (pairInput i j) = true) (i0 : Fin n) (x : Fin n → Bool) :
    f x = decide (2 ≤ (List.ofFn x).count true) := by
  by_cases h : 2 ≤ (List.ofFn x).count true
  · rw [decide_eq_true h]
    rw [List.count_ofFn] at h
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    refine mono (pairInput u v) x ?_ (h2 u v huv)
    intro i hi
    have hi' : i = u ∨ i = v := by simpa [pairInput] using hi
    rcases hi' with rfl | rfl
    · exact hu
    · exact hv
  · rw [decide_eq_false h]
    have hex : ∃ u, ∀ j, x j = true → singleInput u j = true := by
      by_cases hx : ∃ u, x u = true
      · obtain ⟨u, hu⟩ := hx
        refine ⟨u, fun j hj => ?_⟩
        by_contra hne
        have hju : j ≠ u := by simpa [singleInput] using hne
        apply h
        rw [List.count_ofFn]
        exact Finset.one_lt_card.mpr ⟨u, by simp [hu], j, by simp [hj], fun e => hju e.symm⟩
      · refine ⟨i0, fun j hj => absurd ⟨j, hj⟩ hx⟩
    obtain ⟨u, hu⟩ := hex
    cases e : f x with
    | false => rfl
    | true =>
      have := mono x (singleInput u) hu e
      rw [h1 u] at this
      exact absurd this (by simp)
end UCC

/-! ## Nine inputs: the UC-form base from `ThresholdEightCor.m9_lower` -/
namespace Nine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BF := (Fin 9 → Bool) → Bool
def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)
def var (i : Fin 9) : BF := fun x => x i
def ThrL (V : Fin 9 → Prop) (F : BF) : Prop :=
  (∀ i, V i → F (singleInput i) = false) ∧
    ∀ i j, V i → V j → i ≠ j → F (pairInput i j) = true
/-- A monotone UC run computing a 9-input function that is right on weights <= 2 has at least 21 steps. -/
theorem nineLower {f : BF} (hthr : ThrL (fun _ => True) f) {k : ℕ}
    (hu : UC gF MonoA k (fun w => ∃ i, w = var i) f) : 21 ≤ k := by
  have mono := UCC.uc_mono gF (fun _ _ _ _ => rfl) k _ f
    (by rintro w ⟨i, rfl⟩; exact fun _ _ hxy => hxy i) hu
  obtain ⟨C, ok, hs, he⟩ := UCC.uc_circuit gF (fun _ _ _ _ => rfl) var (fun _ _ => rfl) hu
  have spec : ∀ x : Fin 9 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true) :=
    fun x => (he x).trans (UCC.thr_target f mono (fun i => hthr.1 i trivial)
      (fun i j hij => hthr.2 i j trivial trivial hij) 0 x)
  have := PNPFork.ThresholdEightCor.m9_lower C ok spec
  omega
end Nine

/-! ## Ten inputs: functions, restriction, transfer to nine inputs -/
namespace Ten
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
abbrev BF := (Fin 10 → Bool) → Bool
def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)
def var (i : Fin 10) : BF := fun x => x i
def zF : BF := fun _ => false
def rst (p : Fin 10) (a : BF) : BF := fun x => a (Function.update x p false)
def ThrL (V : Fin 10 → Prop) (F : BF) : Prop :=
  (∀ i, V i → F (singleInput i) = false) ∧
    ∀ i j, V i → V j → i ≠ j → F (pairInput i j) = true
theorem gF_zero_left (k : Fin 4) (b : BF) : gF k zF b = zF ∨ gF k zF b = b := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
theorem gF_zero_right (k : Fin 4) (a : BF) : gF k a zF = zF ∨ gF k a zF = a := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
theorem gF_self (k : Fin 4) (a : BF) : gF k a a = zF ∨ gF k a a = a := by
  fin_cases k
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
theorem gF_zero_zero (k : Fin 4) : gF k zF zF = zF := by
  fin_cases k <;> exact funext fun x => by simp [gF, zF, zeroGate]
theorem upd_single {i p : Fin 10} (h : i ≠ p) :
    Function.update (singleInput i) p false = singleInput i := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [singleInput, Ne.symm h]
  · simp [Function.update_of_ne hm]
theorem upd_pair {i j p : Fin 10} (hi : i ≠ p) (hj : j ≠ p) :
    Function.update (pairInput i j) p false = pairInput i j := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [pairInput, Ne.symm hi, Ne.symm hj]
  · simp [Function.update_of_ne hm]
theorem rst_var_self (p : Fin 10) : rst p (var p) = zF :=
  funext fun x => by simp [rst, var, zF]
theorem rst_var_ne {i p : Fin 10} (h : i ≠ p) : rst p (var i) = var i :=
  funext fun x => by simp [rst, var, Function.update_of_ne h]
theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 10 → Bool) :
    (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x' := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x') h
    (fun h => h) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      show zeroGate k (a x) (b x) = zeroGate k (a x') (b x')
      rw [hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])
def dcount (p : Fin 10) (ws : List BF) : ℕ := ws.countP fun w => decide (rst p w = zF)
theorem dcount_cons (p : Fin 10) (a : BF) (l : List BF) :
    dcount p (a :: l) = dcount p l + if rst p a = zF then 1 else 0 := by
  simp [dcount, List.countP_cons]
theorem dcount_rep (p : Fin 10) (n : ℕ) (g : BF) (r : List BF) :
    dcount p (List.replicate n g ++ r) = (if rst p g = zF then n else 0) + dcount p r := by
  simp only [dcount, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all
theorem pot_dead {A : Fin 4 → Prop} (p : Fin 10) {F : BF} (hF : rst p F ≠ zF) {s : ℕ}
    {ws : List BF} (h : TR gF (fun k _ _ => A k) [F] s ws) :
    dcount p ws ≤ s ∧ ∀ S : BF → Prop, (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) →
      UC gF A (s - dcount p ws) S (rst p F) := by
  refine TR.ind (P := fun s ws => dcount p ws ≤ s ∧ ∀ S : BF → Prop,
    (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) → UC gF A (s - dcount p ws) S (rst p F)) h ?_ ?_ ?_
  · refine ⟨by simp [dcount, hF], fun S hS => ?_⟩
    have : dcount p [F] = 0 := by simp [dcount, hF]
    rw [this]
    exact hS F (by simp) hF
  · intro s xs zs hp _ ih
    have hc : dcount p zs = dcount p xs := (hp.countP_eq _).symm
    rw [hc]
    exact ⟨ih.1, fun S hS => ih.2 S fun w hw => hS w (hp.mem_iff.1 hw)⟩
  · intro s a b r k u hk _ ih
    obtain ⟨ih1, ih2⟩ := ih
    have hg : rst p (gF k a b) = gF k (rst p a) (rst p b) := rfl
    rw [dcount_rep] at ih1 ih2
    rw [dcount_cons, dcount_cons]
    have hmem : ∀ (S : BF → Prop), (∀ w ∈ a :: b :: r, rst p w ≠ zF → S (rst p w)) →
        ∀ w ∈ r, rst p w ≠ zF → S (rst p w) := fun S hS w hw => hS w (by simp [hw])
    by_cases ha : rst p a = zF <;> by_cases hb : rst p b = zF
    · have hgz : rst p (gF k a b) = zF := by rw [hg, ha, hb, gF_zero_zero]
      simp only [hgz, ha, hb, ite_true] at ih1 ih2 ⊢
      refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
      intro w hw hwz
      rcases List.mem_append.1 hw with hw | hw
      · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
      · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hgb : rst p (gF k a b) = rst p b := by
          rcases gF_zero_left k (rst p b) with h | h
          · exact absurd (by rw [hg, ha, h]) hgz
          · rw [hg, ha, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgb]
          exact hS b (by simp) hb
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hga : rst p (gF k a b) = rst p a := by
          rcases gF_zero_right k (rst p a) with h | h
          · exact absurd (by rw [hg, hb, h]) hgz
          · rw [hg, hb, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hga]
          exact hS a (by simp) ha
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · simp only [hgz, ha, hb, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => ?_⟩
        have h1 := ih2 (fun w => w = gF k (rst p a) (rst p b) ∨ S w) (by
          intro w hw hwz
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (by rw [List.eq_of_mem_replicate hw, hg])
          · exact Or.inr (hmem S hS w hw hwz))
        have h2 := UC_gate k (rst p a) (rst p b) hk (hS a (by simp) ha) (hS b (by simp) hb) h1
        exact UC_le (by omega) h2
theorem ex_third : ∀ p q : Fin 10, ∃ r, r ≠ p ∧ r ≠ q := by decide
theorem thr_rst {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 10) :
    (∀ j, rst p F (singleInput (p.succAbove j)) = false) ∧
    (∀ j j', j ≠ j' → rst p F (pairInput (p.succAbove j) (p.succAbove j')) = true) := by
  refine ⟨fun j => ?_, fun j j' hj => ?_⟩
  · show F (Function.update (singleInput (p.succAbove j)) p false) = false
    rw [upd_single (Fin.succAbove_ne p j)]
    exact hF.1 _ trivial
  · show F (Function.update (pairInput (p.succAbove j) (p.succAbove j')) p false) = true
    rw [upd_pair (Fin.succAbove_ne p j) (Fin.succAbove_ne p j')]
    exact hF.2 _ _ trivial trivial fun h => hj (Fin.succAbove_right_injective h)
theorem thr_rst_ne {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 10) : rst p F ≠ zF := by
  intro h
  have := (thr_rst hF p).2 0 1 (by decide)
  rw [h] at this
  exact Bool.noConfusion this
theorem thr_ne_zero {F : BF} (hF : ThrL (fun _ => True) F) : F ≠ zF := by
  intro h
  have := hF.2 0 1 trivial trivial (by decide)
  rw [h] at this
  exact Bool.noConfusion this
theorem to_run {A : Fin 4 → Prop} {F : BF} (hF : ThrL (fun _ => True) F) {t : ℕ}
    (hu : UC gF A t (fun w => ∃ i, w = var i) F) :
    ∃ t', t' ≤ t ∧ ∃ ws : List BF, (∀ w ∈ ws, ∃ i, w = var i) ∧
      TR gF (fun k _ _ => A k) [F] t' ws := by
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gF zF A (fun _ => True) (fun _ _ _ _ _ => trivial)
    gF_zero_left gF_zero_right gF_self t _ F (fun _ _ => trivial) (thr_ne_zero hF) hu
  exact ⟨t', ht, ws, fun w hw => (hws w hw).1, TR.monoC (fun _ _ _ h => h.1) hr⟩
theorem gF_and (a b : BF) : gF 0 a b = fun p => a p && b p := rfl
theorem gF_or (a b : BF) : gF 1 a b = fun p => a p || b p := rfl
def gv (g : Gate) (W : List BF) : BF :=
  fun x => g.op.eval (g.inputs.map fun i => (W.getD i zF) x)
def wiresF : List Gate → List BF → List BF
  | [], W => W
  | g :: gs, W => wiresF gs (W ++ [gv g W])
theorem getD_map_x (W : List BF) (i : ℕ) (x : Fin 10 → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zF) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl
theorem wires_eq (x : Fin 10 → Bool) : ∀ (gs : List Gate) (W : List BF),
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (W.map fun w => w x) = (wiresF gs W).map fun w => w x
  | [], W => rfl
  | g :: gs, W => by
    simp only [List.foldl_cons, wiresF]
    rw [← wires_eq x gs (W ++ [gv g W])]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, gv, getD_map_x]
theorem getD_mem (W : List BF) (i : ℕ) : W.getD i zF ∈ W ∨ W.getD i zF = zF := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : W[i]? with _ | a
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)
def target (x : Fin 10 → Bool) : Bool := decide (2 ≤ (List.ofFn x).count true)
theorem targetThr : ThrL (fun _ => True) target := by
  constructor <;> decide +kernel
def proj (p : Fin 10) (w : BF) : Nine.BF := fun y => w (p.insertNth false y)
theorem projVar (p : Fin 10) (j : Fin 9) : proj p (var (p.succAbove j)) = Nine.var j := by
  funext y
  simp [proj, var, Nine.var]
theorem projectThr : ∀ p : Fin 10, Nine.ThrL (fun _ => True) (proj p (rst p target)) := by
  unfold Nine.ThrL
  decide +kernel
theorem transfer {A : Fin 4 → Prop} (low : ℕ)
    (lb : ∀ (f : Nine.BF), Nine.ThrL (fun _ => True) f →
      ∀ k : ℕ, UC Nine.gF A k (fun w => ∃ i, w = Nine.var i) f → low ≤ k)
    {s : ℕ} {ws : List BF}
    (h : TR gF (fun k _ _ => A k) [target] s ws)
    (hw : ∀ w ∈ ws, ∃ i, w = var i) : low+2 ≤ s := by
  have hF := targetThr
  rcases s with _ | s
  · have hp := (TR.inv h).1 rfl
    obtain ⟨i, hi⟩ := hw target (hp.mem_iff.2 (by simp))
    have := hF.1 i trivial
    rw [hi] at this
    simp [var, singleInput] at this
  · obtain ⟨k, u, a, b, r, -, hp, hr⟩ := (TR.inv h).2 s rfl
    obtain ⟨p, rfl⟩ := hw a (hp.mem_iff.2 (by simp))
    obtain ⟨q, rfl⟩ := hw b (hp.mem_iff.2 (by simp))
    have hcnt : dcount p ws = dcount p (var p :: var q :: r) := hp.countP_eq _
    have key : 2 ≤ dcount p ws := by
      rw [hcnt, dcount_cons, dcount_cons]
      by_cases hpq : p = q
      · subst hpq; simp [rst_var_self]
      by_cases hmem : var p ∈ r
      · have : 1 ≤ dcount p r := by
          unfold dcount
          exact List.countP_pos_iff.2 ⟨var p, hmem, by simp [rst_var_self]⟩
        simp only [rst_var_self, ite_true]
        omega
      exfalso
      have hrv : ∀ w ∈ r, ∃ i, i ≠ p ∧ w = var i := by
        intro w hw'
        obtain ⟨i, hi⟩ := hw w (hp.mem_iff.2 (by simp [hw']))
        refine ⟨i, ?_, hi⟩
        rintro rfl
        exact hmem (hi ▸ hw')
      obtain ⟨β, c, hβ⟩ := (zeroGate_canalizes k).1
      cases β
      · obtain ⟨r₀, hr1, hr2⟩ := ex_third p q
        have hd := TRF_det hr (pairInput p r₀) (singleInput r₀) (by
          intro w hw'
          rcases List.mem_append.1 hw' with hw' | hw'
          · rw [List.eq_of_mem_replicate hw']
            have e1 : var q (pairInput p r₀) = false := by
              simp [var, pairInput, Ne.symm hpq, Ne.symm hr2]
            have e2 : var q (singleInput r₀) = false := by simp [var, singleInput, Ne.symm hr2]
            show zeroGate k (var p _) (var q _) = zeroGate k (var p _) (var q _)
            rw [e1, e2, hβ, hβ]
          · obtain ⟨i, hi, rfl⟩ := hrv w hw'
            simp [var, pairInput, singleInput, hi]) target (by simp)
        rw [hF.1 r₀ trivial, hF.2 p r₀ trivial trivial (Ne.symm hr1)] at hd
        exact Bool.noConfusion hd
      · have hd := TRF_det hr (pairInput p q) (singleInput q) (by
          intro w hw'
          rcases List.mem_append.1 hw' with hw' | hw'
          · rw [List.eq_of_mem_replicate hw']
            have e1 : var q (pairInput p q) = true := by simp [var, pairInput]
            have e2 : var q (singleInput q) = true := by simp [var, singleInput]
            show zeroGate k (var p _) (var q _) = zeroGate k (var p _) (var q _)
            rw [e1, e2, hβ, hβ]
          · obtain ⟨i, hi, rfl⟩ := hrv w hw'
            simp [var, pairInput, singleInput, hi]) target (by simp)
        rw [hF.1 q trivial, hF.2 p q trivial trivial hpq] at hd
        exact Bool.noConfusion hd
    obtain ⟨h1, h2⟩ := pot_dead p (thr_rst_ne hF p) h
    have h3 := h2 (fun w => ∃ j, w = var (p.succAbove j)) (by
      intro w hw' hwz
      obtain ⟨i, rfl⟩ := hw w hw'
      by_cases hi : i = p
      · subst hi; exact absurd (rst_var_self i) hwz
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        exact ⟨j, by rw [rst_var_ne hi, hj]⟩)
    have mapped := UC_map (G' := Nine.gF) (proj p) (fun _ _ _ => rfl)
      _ _ (fun w => ∃ i, w = Nine.var i) _
      (by rintro w ⟨i, rfl⟩; exact ⟨i, projVar p i⟩) h3
    have hh := lb _ (projectThr p) _ mapped
    omega
end Ten

/-! ## Packing with four shared subformulas H, G, K, L and top formula Q -/
namespace Pack
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound.OneShare
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSeven (delta erase oval charged bot supB Below erase_eval
  erase_charge rcuts rcharge rsep wVar wLast belowBot belowLast belowX belowY sup_in sup_snoc delta_snoc val0 gap)
open PNPFork.ThresholdEight.Pack (snoc_bot)

theorem ws1 (t : Formula 11) (i : Fin 10) (b : Bool) :
    wOcc (Fin.snoc (singleInput i) b) t =
      formOcc t i.castSucc + b.toNat * formOcc t (Fin.last 10) := by
  rw [wLast]
  congr 1
  rw [← wVar]
  have h : ∀ i : Fin 10, (Fin.snoc (singleInput i) false : Fin 11 → Bool) = singleInput i.castSucc := by
    decide +kernel
  rw [h]
theorem ws2 (t : Formula 12) (i : Fin 10) (b c : Bool) :
    wOcc (Fin.snoc (Fin.snoc (singleInput i) b) c) t =
      formOcc t i.castSucc.castSucc + b.toNat * formOcc t (Fin.last 10).castSucc +
      c.toNat * formOcc t (Fin.last 11) := by
  induction t with
  | nil => simp [wOcc,formOcc]
  | node a l r hl hr =>
    cases a with
    | inr op => simp only [wOcc,formOcc,hl,hr,Nat.mul_add]; omega
    | inl j =>
      generalize_proofs
      exact (show ∀ (i : Fin 10) (j : Fin 12) (b c : Bool),
        ((Fin.snoc (Fin.snoc (singleInput i) b) c : Fin 12 → Bool) j).toNat =
        (if j=i.castSucc.castSucc then 1 else 0) +
        b.toNat*(if j=(Fin.last 10).castSucc then 1 else 0) +
        c.toNat*(if j=Fin.last 11 then 1 else 0) by decide +kernel) i j b c
theorem ws3 (t : Formula 13) (i : Fin 10) (b c d : Bool) :
    wOcc (Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) b) c) d) t =
      formOcc t i.castSucc.castSucc.castSucc + b.toNat * formOcc t (Fin.last 10).castSucc.castSucc +
      c.toNat * formOcc t (Fin.last 11).castSucc + d.toNat * formOcc t (Fin.last 12) := by
  induction t with
  | nil => simp [wOcc,formOcc]
  | node a l r hl hr =>
    cases a with
    | inr op => simp only [wOcc,formOcc,hl,hr,Nat.mul_add]; omega
    | inl j =>
      generalize_proofs
      exact (show ∀ (i : Fin 10) (j : Fin 13) (b c d : Bool),
        ((Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) b) c) d : Fin 13 → Bool) j).toNat =
        (if j=i.castSucc.castSucc.castSucc then 1 else 0) +
        b.toNat*(if j=(Fin.last 10).castSucc.castSucc then 1 else 0) +
        c.toNat*(if j=(Fin.last 11).castSucc then 1 else 0) +
        d.toNat*(if j=Fin.last 12 then 1 else 0) by decide +kernel) i j b c d
theorem ws4 (t : Formula 14) (i : Fin 10) (b c d e : Bool) :
    wOcc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) b) c) d) e) t =
      formOcc t i.castSucc.castSucc.castSucc.castSucc +
      b.toNat * formOcc t (Fin.last 10).castSucc.castSucc.castSucc +
      c.toNat * formOcc t (Fin.last 11).castSucc.castSucc + d.toNat * formOcc t (Fin.last 12).castSucc +
      e.toNat * formOcc t (Fin.last 13) := by
  induction t with
  | nil => simp [wOcc,formOcc]
  | node a l r hl hr =>
    cases a with
    | inr op => simp only [wOcc,formOcc,hl,hr,Nat.mul_add]; omega
    | inl j =>
      generalize_proofs
      exact (show ∀ (i : Fin 10) (j : Fin 14) (b c d e : Bool),
        ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) b) c) d) e : Fin 14 → Bool) j).toNat =
        (if j=i.castSucc.castSucc.castSucc.castSucc then 1 else 0) +
        b.toNat*(if j=(Fin.last 10).castSucc.castSucc.castSucc then 1 else 0) +
        c.toNat*(if j=(Fin.last 11).castSucc.castSucc then 1 else 0) +
        d.toNat*(if j=(Fin.last 12).castSucc then 1 else 0) +
        e.toNat*(if j=Fin.last 13 then 1 else 0) by decide +kernel) i j b c d e

abbrev V := Fin 10
abbrev X := V → Bool
def inG (H : Formula 10) (x : X) : Fin 11 → Bool := Fin.snoc x (formEval H x)
def inK (H : Formula 10) (G : Formula 11) (x : X) : Fin 12 → Bool :=
  Fin.snoc (inG H x) (formEval G (inG H x))
def inL (H : Formula 10) (G : Formula 11) (K : Formula 12) (x : X) : Fin 13 → Bool :=
  Fin.snoc (inK H G x) (formEval K (inK H G x))
def inQ (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (x : X) : Fin 14 → Bool :=
  Fin.snoc (inL H G K x) (formEval L (inL H G K x))
def B (H : Formula 10) (i : V) := formEval H (singleInput i)
def C (H : Formula 10) (G : Formula 11) (i : V) := formEval G (inG H (singleInput i))
def D (H : Formula 10) (G : Formula 11) (K : Formula 12) (i : V) := formEval K (inK H G (singleInput i))
def Ev (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (i : V) :=
  formEval L (inL H G K (singleInput i))
def baseG (a : Bool) : Fin 11 → Bool := Fin.snoc bot a
def bG (a b : Bool) (G : Formula 11) : Bool := b || formEval G (baseG a)
def baseK (a b : Bool) (G : Formula 11) : Fin 12 → Bool := Fin.snoc (baseG a) (bG a b G)
def bK (a b c : Bool) (G : Formula 11) (K : Formula 12) : Bool := c || formEval K (baseK a b G)
def baseL (a b c : Bool) (G : Formula 11) (K : Formula 12) : Fin 13 → Bool :=
  Fin.snoc (baseK a b G) (bK a b c G K)
def bL (a b c d : Bool) (G : Formula 11) (K : Formula 12) (L : Formula 13) : Bool :=
  d || formEval L (baseL a b c G K)
def baseQ (a b c d : Bool) (G : Formula 11) (K : Formula 12) (L : Formula 13) : Fin 14 → Bool :=
  Fin.snoc (baseL a b c G K) (bL a b c d G K L)
def active (a b c d : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (i : V) :
    Prop :=
  (a = true → B H i = true) ∧ (b = true → C H G i = true) ∧ (c = true → D H G K i = true) ∧
    (d = true → Ev H G K L i = true)

theorem bg_ok {a : Bool} {H : Formula 10} {i : V} (ha : a = true → B H i = true) :
    Below (baseG a) (inG H (singleInput i)) :=
  belowLast (belowBot _) ha
theorem bc_ok {a b : Bool} {H : Formula 10} {G : Formula 11} {i : V} (ha : a = true → B H i = true)
    (hb : b = true → C H G i = true) : bG a b G = true → C H G i = true := by
  intro h
  have dis : b = true ∨ formEval G (baseG a) = true := by simpa [bG] using h
  rcases dis with h | h
  · exact hb h
  · exact monotone_eval G (bg_ok ha) h
theorem bk_ok {a b : Bool} {H : Formula 10} {G : Formula 11} {i : V} (ha : a = true → B H i = true)
    (hb : b = true → C H G i = true) : Below (baseK a b G) (inK H G (singleInput i)) :=
  belowLast (bg_ok ha) (bc_ok ha hb)
theorem bd_ok {a b c : Bool} {H : Formula 10} {G : Formula 11} {K : Formula 12} {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) : bK a b c G K = true → D H G K i = true := by
  intro h
  have dis : c = true ∨ formEval K (baseK a b G) = true := by simpa [bK] using h
  rcases dis with h | h
  · exact hc h
  · exact monotone_eval K (bk_ok ha hb) h
theorem bl_ok {a b c : Bool} {H : Formula 10} {G : Formula 11} {K : Formula 12} {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) : Below (baseL a b c G K) (inL H G K (singleInput i)) :=
  belowLast (bk_ok ha hb) (bd_ok ha hb hc)
theorem be_ok {a b c d : Bool} {H : Formula 10} {G : Formula 11} {K : Formula 12} {L : Formula 13} {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) (hd : d = true → Ev H G K L i = true) :
    bL a b c d G K L = true → Ev H G K L i = true := by
  intro h
  have dis : d = true ∨ formEval L (baseL a b c G K) = true := by simpa [bL] using h
  rcases dis with h | h
  · exact hd h
  · exact monotone_eval L (bl_ok ha hb hc) h
theorem bq_ok {a b c d : Bool} {H : Formula 10} {G : Formula 11} {K : Formula 12} {L : Formula 13} {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) (hd : d = true → Ev H G K L i = true) :
    Below (baseQ a b c d G K L) (inQ H G K L (singleInput i)) :=
  belowLast (bl_ok ha hb hc) (be_ok ha hb hc hd)

def ch (a : Bool) (H : Formula 10) : List (V → Option Bool) :=
  if a then [] else rcuts bot singleInput H
def cg (a b : Bool) (H : Formula 10) (G : Formula 11) : List (V → Option Bool) :=
  if b then [] else rcuts (baseG a) (fun i => inG H (singleInput i)) G
def ck (a b c : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) : List (V → Option Bool) :=
  if c then [] else rcuts (baseK a b G) (fun i => inK H G (singleInput i)) K
def cl (a b c d : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) :
    List (V → Option Bool) :=
  if d then [] else rcuts (baseL a b c G K) (fun i => inL H G K (singleInput i)) L
def cq (a b c d : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (Q : Formula 14) :
    List (V → Option Bool) :=
  rcuts (baseQ a b c d G K L) (fun i => inQ H G K L (singleInput i)) Q
def layers (a b c d : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13)
    (Q : Formula 14) :=
  ch a H ++ cg a b H G ++ ck a b c H G K ++ cl a b c d H G K L ++ cq a b c d H G K L Q

theorem rootSep (a b c d : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13)
    (Q : Formula 14) (i j : V) (iy : active a b c d H G K L i) (jy : active a b c d H G K L j)
    (loi : formEval Q (inQ H G K L (singleInput i)) = false)
    (loj : formEval Q (inQ H G K L (singleInput j)) = false)
    (hi : formEval Q (inQ H G K L (pairInput i j)) = true) :
    FormulaSeparates (layers a b c d H G K L Q) i j := by
  have h1 := monotone_eval H (belowX i j)
  have h2 := monotone_eval H (belowY i j)
  by_cases eH : formEval H (pairInput i j) = (B H i || B H j)
  · have se : supB (inG H (singleInput i)) (inG H (singleInput j)) = inG H (pairInput i j) := by
      rw [inG,inG,inG,sup_snoc,sup_in,eH]; rfl
    have g1 := monotone_eval G (belowLast (belowX i j) h1)
    have g2 := monotone_eval G (belowLast (belowY i j) h2)
    by_cases eG : formEval G (inG H (pairInput i j)) = (C H G i || C H G j)
    · have se' : supB (inK H G (singleInput i)) (inK H G (singleInput j)) = inK H G (pairInput i j) := by
        rw [inK,inK,inK,sup_snoc,se,eG]; rfl
      have k1 := monotone_eval K (belowLast (belowLast (belowX i j) h1) g1)
      have k2 := monotone_eval K (belowLast (belowLast (belowY i j) h2) g2)
      by_cases eK : formEval K (inK H G (pairInput i j)) = (D H G K i || D H G K j)
      · have se'' : supB (inL H G K (singleInput i)) (inL H G K (singleInput j)) =
            inL H G K (pairInput i j) := by
          rw [inL,inL,inL,sup_snoc,se',eK]; rfl
        have l1 := monotone_eval L (belowLast (belowLast (belowLast (belowX i j) h1) g1) k1)
        have l2 := monotone_eval L (belowLast (belowLast (belowLast (belowY i j) h2) g2) k2)
        by_cases eL : formEval L (inL H G K (pairInput i j)) = (Ev H G K L i || Ev H G K L j)
        · have s4 : supB (inQ H G K L (singleInput i)) (inQ H G K L (singleInput j)) =
              inQ H G K L (pairInput i j) := by
            rw [inQ,inQ,inQ,sup_snoc,se'',eL]; rfl
          obtain ⟨c',hc,ep⟩ := rsep (baseQ a b c d G K L) (fun k => inQ H G K L (singleInput k)) Q i j
            (bq_ok iy.1 iy.2.1 iy.2.2.1 iy.2.2.2) (bq_ok jy.1 jy.2.1 jy.2.2.1 jy.2.2.2) (s4 ▸ hi) loi loj
          exact ⟨c',List.mem_append_right _ hc,ep⟩
        · change (Ev H G K L i = true → formEval L (inL H G K (pairInput i j)) = true) at l1
          change (Ev H G K L j = true → formEval L (inL H G K (pairInput i j)) = true) at l2
          have vals : Ev H G K L i = false ∧ Ev H G K L j = false ∧
              formEval L (inL H G K (pairInput i j)) = true := gap _ _ _ l1 l2 eL
          have dd : d = false := by
            cases d
            · rfl
            · exact absurd (iy.2.2.2 rfl) (by simp [vals.1])
          obtain ⟨c',hc,ep⟩ := rsep (baseL a b c G K) (fun k => inL H G K (singleInput k)) L i j
            (bl_ok iy.1 iy.2.1 iy.2.2.1) (bl_ok jy.1 jy.2.1 jy.2.2.1) (se'' ▸ vals.2.2) vals.1 vals.2.1
          have mem : c' ∈ cl a b c d H G K L := by simpa [cl,dd] using hc
          exact ⟨c',List.mem_append_left _ (List.mem_append_right _ mem),ep⟩
      · change (D H G K i = true → formEval K (inK H G (pairInput i j)) = true) at k1
        change (D H G K j = true → formEval K (inK H G (pairInput i j)) = true) at k2
        have vals : D H G K i = false ∧ D H G K j = false ∧
            formEval K (inK H G (pairInput i j)) = true := gap _ _ _ k1 k2 eK
        have cc : c = false := by
          cases c
          · rfl
          · exact absurd (iy.2.2.1 rfl) (by simp [vals.1])
        obtain ⟨c',hc,ep⟩ := rsep (baseK a b G) (fun k => inK H G (singleInput k)) K i j
          (bk_ok iy.1 iy.2.1) (bk_ok jy.1 jy.2.1) (se' ▸ vals.2.2) vals.1 vals.2.1
        have mem : c' ∈ ck a b c H G K := by simpa [ck,cc] using hc
        exact ⟨c',List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)),ep⟩
    · change (C H G i = true → formEval G (inG H (pairInput i j)) = true) at g1
      change (C H G j = true → formEval G (inG H (pairInput i j)) = true) at g2
      have vals : C H G i = false ∧ C H G j = false ∧ formEval G (inG H (pairInput i j)) = true :=
        gap _ _ _ g1 g2 eG
      have bb : b = false := by
        cases b
        · rfl
        · exact absurd (iy.2.1 rfl) (by simp [vals.1])
      obtain ⟨c',hc,ep⟩ := rsep (baseG a) (fun k => inG H (singleInput k)) G i j
        (bg_ok iy.1) (bg_ok jy.1) (se ▸ vals.2.2) vals.1 vals.2.1
      have mem : c' ∈ cg a b H G := by simpa [cg,bb] using hc
      exact ⟨c',List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ mem))),ep⟩
  · change (B H i = true → formEval H (pairInput i j) = true) at h1
    change (B H j = true → formEval H (pairInput i j) = true) at h2
    have vals : B H i = false ∧ B H j = false ∧ formEval H (pairInput i j) = true :=
      gap _ _ _ h1 h2 eH
    have aa : a = false := by
      cases a
      · rfl
      · exact absurd (iy.1 rfl) (by simp [vals.1])
    obtain ⟨c',hc,ep⟩ := rsep bot singleInput H i j (belowBot _) (belowBot _)
      (sup_in i j ▸ vals.2.2) vals.1 vals.2.1
    have mem : c' ∈ ch a H := by simpa [ch,aa] using hc
    exact ⟨c',List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ mem))),ep⟩

abbrev hraw (H : Formula 10) (i : V) := formOcc H i
abbrev graw (G : Formula 11) (i : V) := formOcc G i.castSucc
abbrev kraw (K : Formula 12) (i : V) := formOcc K i.castSucc.castSucc
abbrev lraw (L : Formula 13) (i : V) := formOcc L i.castSucc.castSucc.castSucc
abbrev qraw (Q : Formula 14) (i : V) := formOcc Q i.castSucc.castSucc.castSucc.castSucc
abbrev gh (G : Formula 11) := formOcc G (Fin.last 10)
abbrev kh (K : Formula 12) := formOcc K (Fin.last 10).castSucc
abbrev lh (L : Formula 13) := formOcc L (Fin.last 10).castSucc.castSucc
abbrev qh (Q : Formula 14) := formOcc Q (Fin.last 10).castSucc.castSucc.castSucc
abbrev kg (K : Formula 12) := formOcc K (Fin.last 11)
abbrev lg (L : Formula 13) := formOcc L (Fin.last 11).castSucc
abbrev qg (Q : Formula 14) := formOcc Q (Fin.last 11).castSucc.castSucc
abbrev lk (L : Formula 13) := formOcc L (Fin.last 12)
abbrev qk (Q : Formula 14) := formOcc Q (Fin.last 12).castSucc
abbrev ql (Q : Formula 14) := formOcc Q (Fin.last 13)

theorem deltaG (a : Bool) (H : Formula 10) (i : V) :
    (fun j => delta (baseG a j) (inG H (singleInput i) j)) =
      Fin.snoc (singleInput i) (delta a (B H i)) :=
  delta_snoc bot (singleInput i) a (B H i)
theorem deltaK (a b : Bool) (H : Formula 10) (G : Formula 11) (i : V) :
    (fun j => delta (baseK a b G j) (inK H G (singleInput i) j)) =
      Fin.snoc (Fin.snoc (singleInput i) (delta a (B H i))) (delta (bG a b G) (C H G i)) := by
  unfold baseK inK
  rw [delta_snoc, deltaG]
  rfl
theorem deltaL (a b c : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (i : V) :
    (fun j => delta (baseL a b c G K j) (inL H G K (singleInput i) j)) =
      Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) (delta a (B H i))) (delta (bG a b G) (C H G i)))
        (delta (bK a b c G K) (D H G K i)) := by
  unfold baseL inL
  rw [delta_snoc, deltaK]
  rfl
theorem deltaQ (a b c d : Bool) (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (i : V) :
    (fun j => delta (baseQ a b c d G K L j) (inQ H G K L (singleInput i) j)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) (delta a (B H i))) (delta (bG a b G) (C H G i)))
        (delta (bK a b c G K) (D H G K i))) (delta (bL a b c d G K L) (Ev H G K L i)) := by
  unfold baseQ inQ
  rw [delta_snoc, deltaL]
  rfl

theorem chargeH (H : Formula 10) (i : V) :
    width (ch false H) i + (B H i).toNat ≤ hraw H i := by
  have h := rcharge bot singleInput H i (belowBot _)
  rw [val0] at h
  change width (rcuts bot singleInput H) i + (formEval H (singleInput i)).toNat ≤
    wOcc (singleInput i) H at h
  simpa [ch,B,wVar] using h
theorem chargeG {a : Bool} {H : Formula 10} (G : Formula 11) {i : V} (ha : a = true → B H i = true) :
    width (cg a false H G) i + (delta (formEval G (baseG a)) (C H G i)).toNat ≤
      graw G i + (delta a (B H i)).toNat * gh G := by
  have h := rcharge (baseG a) (fun k => inG H (singleInput k)) G i (bg_ok ha)
  rw [deltaG, ws1] at h
  exact h
theorem chargeK {a b : Bool} {H : Formula 10} {G : Formula 11} (K : Formula 12) {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true) :
    width (ck a b false H G K) i + (delta (formEval K (baseK a b G)) (D H G K i)).toNat ≤
      kraw K i + (delta a (B H i)).toNat * kh K + (delta (bG a b G) (C H G i)).toNat * kg K := by
  have h := rcharge (baseK a b G) (fun k => inK H G (singleInput k)) K i (bk_ok ha hb)
  rw [deltaK, ws2] at h
  exact h
theorem chargeL {a b c : Bool} {H : Formula 10} {G : Formula 11} {K : Formula 12} (L : Formula 13) {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true) (hc : c = true → D H G K i = true) :
    width (cl a b c false H G K L) i + (delta (formEval L (baseL a b c G K)) (Ev H G K L i)).toNat ≤
      lraw L i + (delta a (B H i)).toNat * lh L + (delta (bG a b G) (C H G i)).toNat * lg L +
        (delta (bK a b c G K) (D H G K i)).toNat * lk L := by
  have h := rcharge (baseL a b c G K) (fun k => inL H G K (singleInput k)) L i (bl_ok ha hb hc)
  rw [deltaL, ws3] at h
  exact h
theorem chargeQ {a b c d : Bool} {H : Formula 10} {G : Formula 11} {K : Formula 12} {L : Formula 13}
    (Q : Formula 14) {i : V} (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) (hd : d = true → Ev H G K L i = true) :
    width (cq a b c d H G K L Q) i ≤ qraw Q i + (delta a (B H i)).toNat * qh Q +
      (delta (bG a b G) (C H G i)).toNat * qg Q + (delta (bK a b c G K) (D H G K i)).toNat * qk Q +
      (delta (bL a b c d G K L) (Ev H G K L i)).toNat * ql Q := by
  have h := rcharge (baseQ a b c d G K L) (fun k => inQ H G K L (singleInput k)) Q i (bq_ok ha hb hc hd)
  rw [deltaQ, ws4] at h
  exact (Nat.le_add_right ..).trans h

theorem baseG_ff : baseG false = bot := snoc_bot
theorem gzero (G : Formula 11) : formEval G (baseG false) = false := by
  rw [baseG_ff, val0]
theorem baseK_ff (G : Formula 11) : baseK false false G = bot := by
  unfold baseK
  rw [show bG false false G = false by simp [bG, gzero], baseG_ff]
  exact snoc_bot
theorem kzero (G : Formula 11) (K : Formula 12) : formEval K (baseK false false G) = false := by
  rw [baseK_ff, val0]
theorem baseL_fff (G : Formula 11) (K : Formula 12) : baseL false false false G K = bot := by
  unfold baseL
  rw [show bK false false false G K = false by simp [bK, kzero], baseK_ff]
  exact snoc_bot
theorem lzero (G : Formula 11) (K : Formula 12) (L : Formula 13) :
    formEval L (baseL false false false G K) = false := by
  rw [baseL_fff, val0]

/-- Width bound for pattern (a,b,c,d): 2 + #fresh shared values - #dropped formulas with base value 0.
`g`, `k`, `l` = G, K, L at their base points. -/
def wb (a b c d p q r u g k l : Bool) : ℕ :=
  2 + ((!a && p).toNat + (!b && !g && q).toNat + (!c && !k && r).toNat + (!d && !l && u).toNat) -
    (a.toNat + (b && !g).toNat + (c && !k).toNat + (d && !l).toNat)
/-- Hall test: every dropped formula with base value 0 and every fresh shared value needs one fresh read,
from the input (at most 2) or from an earlier fresh shared value (at most 2 each). -/
def feas (a b c d p q r u g k l : Bool) : Bool :=
  let fH := !a && p
  let fG := !b && !g && q
  let fK := !c && !k && r
  let fL := !d && !l && u
  let dH := (a || fH).toNat
  let dG := ((b && !g) || fG).toNat
  let dK := ((c && !k) || fK).toNat
  let dL := ((d && !l) || fL).toNat
  if fH then true else if fG then decide (dH + dG ≤ 2) else if fK then decide (dH + dG + dK ≤ 2)
  else decide (dH + dG + dK + dL ≤ 2)

set_option maxHeartbeats 0 in
theorem arith {a b c d p q r u g k l : Bool}
    {wH wG wK wL wQ hr gr kr lr qr gh kh lh qh kg lg qg lk qk ql : ℕ}
    (cost : hr + gr + kr + lr + qr ≤ 2) (cH : gh + kh + lh + qh ≤ 2) (cG : kg + lg + qg ≤ 2)
    (cK : lk + qk ≤ 2) (cL : ql ≤ 2)
    (sa : a = true → p = true) (sb : (b || g) = true → q = true) (sc : (c || k) = true → r = true)
    (sd : (d || l) = true → u = true)
    (h : wH + p.toNat ≤ hr)
    (hg : wG + (delta g q).toNat ≤ gr + (delta a p).toNat * gh)
    (hk : wK + (delta k r).toNat ≤ kr + (delta a p).toNat * kh + (delta (b || g) q).toNat * kg)
    (hl : wL + (delta l u).toNat ≤ lr + (delta a p).toNat * lh + (delta (b || g) q).toNat * lg +
      (delta (c || k) r).toNat * lk)
    (hq : wQ ≤ qr + (delta a p).toNat * qh + (delta (b || g) q).toNat * qg +
      (delta (c || k) r).toNat * qk + (delta (d || l) u).toNat * ql) :
    (if a then 0 else wH) + (if b then 0 else wG) + (if c then 0 else wK) + (if d then 0 else wL) + wQ ≤
      wb a b c d p q r u g k l ∧ feas a b c d p q r u g k l = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> cases r <;> cases u <;>
    cases g <;> cases k <;> cases l <;> simp [delta, wb, feas] at * <;> omega

theorem widthLimits (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (Q : Formula 14)
    (cost : ∀ i, hraw H i + graw G i + kraw K i + lraw L i + qraw Q i ≤ 2)
    (cH : gh G + kh K + lh L + qh Q ≤ 2) (cG : kg K + lg L + qg Q ≤ 2) (cK : lk L + qk Q ≤ 2)
    (cL : ql Q ≤ 2) :
    ∀ a b c d i, active a b c d H G K L i →
      width (layers a b c d H G K L Q) i ≤ wb a b c d (B H i) (C H G i) (D H G K i) (Ev H G K L i)
          (formEval G (baseG a)) (formEval K (baseK a b G)) (formEval L (baseL a b c G K)) ∧
      feas a b c d (B H i) (C H G i) (D H G K i) (Ev H G K L i)
          (formEval G (baseG a)) (formEval K (baseK a b G)) (formEval L (baseL a b c G K)) = true := by
  intro a b c d i iy
  have h := chargeH H i
  have g := chargeG G iy.1
  have k := chargeK K iy.1 iy.2.1
  have l := chargeL L iy.1 iy.2.1 iy.2.2.1
  have q := chargeQ Q iy.1 iy.2.1 iy.2.2.1 iy.2.2.2
  have sb := bc_ok iy.1 iy.2.1
  have sc := bd_ok iy.1 iy.2.1 iy.2.2.1
  have sd := be_ok iy.1 iy.2.1 iy.2.2.1 iy.2.2.2
  have e : width (layers a b c d H G K L Q) i =
      (if a then 0 else width (ch false H) i) + (if b then 0 else width (cg a false H G) i) +
      (if c then 0 else width (ck a b false H G K) i) + (if d then 0 else width (cl a b c false H G K L) i) +
      width (cq a b c d H G K L Q) i := by
    simp only [layers, width, List.countP_append]
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [e]
  exact arith (cost i) cH cG cK cL iy.1 sb sc sd h g k l q

def room (a b c d : Bool) : ℕ :=
  match a, b, c, d with
  | false, false, false, false => 64
  | false, false, false, true => 16
  | false, false, true, false => 16
  | false, false, true, true => 4
  | false, true, false, false => 16
  | false, true, false, true => 4
  | false, true, true, false => 4
  | false, true, true, true => 0
  | true, false, false, false => 16
  | true, false, false, true => 4
  | true, false, true, false => 4
  | true, false, true, true => 2
  | true, true, false, false => 4
  | true, true, false, true => 0
  | true, true, true, false => 0
  | true, true, true, true => 0
def act (a b c d p q r u : Bool) : Bool := (!a || p) && (!b || q) && (!c || r) && (!d || u)
theorem act_iff : ∀ a b c d p q r u : Bool, act a b c d p q r u = true ↔
    ((a = true → p = true) ∧ (b = true → q = true) ∧ (c = true → r = true) ∧ (d = true → u = true)) := by
  decide
def mass (a b c d p q r u g k l : Bool) : ℕ :=
  if act a b c d p q r u = true then room a b c d / 2 ^ wb a b c d p q r u g k l else 0
def okP (a b c d p q r u g k l : Bool) : Bool := !(act a b c d p q r u) || feas a b c d p q r u g k l
theorem fitted (a b c d p q r u g k l : Bool) :
    2 ^ wb a b c d p q r u g k l * mass a b c d p q r u g k l ≤ room a b c d := by
  unfold mass
  split
  · exact Nat.mul_div_le _ _
  · simp
theorem inactive {a b c d p q r u : Bool} (g k l : Bool)
    (h : ¬ ((a = true → p = true) ∧ (b = true → q = true) ∧ (c = true → r = true) ∧ (d = true → u = true))) :
    mass a b c d p q r u g k l = 0 := by
  have e : act a b c d p q r u = false := by
    cases e : act a b c d p q r u
    · rfl
    · exact absurd ((act_iff _ _ _ _ _ _ _ _).1 e) h
  simp [mass, e]
def gOf (g1 a : Bool) : Bool := a && g1
def kOf (k01 k10 k11 : Bool) : Bool → Bool → Bool
  | false, false => false
  | false, true => k01
  | true, false => k10
  | true, true => k11
def lOf (l001 l010 l011 l100 l101 l110 l111 : Bool) : Bool → Bool → Bool → Bool
  | false, false, false => false
  | false, false, true => l001
  | false, true, false => l010
  | false, true, true => l011
  | true, false, false => l100
  | true, false, true => l101
  | true, true, false => l110
  | true, true, true => l111
theorem total_mass : ∀ p q r u g1 k01 k10 k11 l001 l010 l011 l100 l101 l110 l111 : Bool,
    (okP false false false false p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false false) &&
      okP false false false true p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false false) &&
      okP false false true false p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false true) &&
      okP false false true true p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false true) &&
      okP false true false false p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true false) &&
      okP false true false true p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true false) &&
      okP false true true false p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true true) &&
      okP false true true true p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true true) &&
      okP true false false false p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false false) &&
      okP true false false true p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false false) &&
      okP true false true false p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false true) &&
      okP true false true true p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false true) &&
      okP true true false false p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true false) &&
      okP true true false true p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true false) &&
      okP true true true false p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true true) &&
      okP true true true true p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true true)) = true →
    16 ≤ mass false false false false p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false false) +
      mass false false false true p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false false) +
      mass false false true false p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false true) +
      mass false false true true p q r u (gOf g1 false) (kOf k01 k10 k11 false false) (lOf l001 l010 l011 l100 l101 l110 l111 false false true) +
      mass false true false false p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true false) +
      mass false true false true p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true false) +
      mass false true true false p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true true) +
      mass false true true true p q r u (gOf g1 false) (kOf k01 k10 k11 false true) (lOf l001 l010 l011 l100 l101 l110 l111 false true true) +
      mass true false false false p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false false) +
      mass true false false true p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false false) +
      mass true false true false p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false true) +
      mass true false true true p q r u (gOf g1 true) (kOf k01 k10 k11 true false) (lOf l001 l010 l011 l100 l101 l110 l111 true false true) +
      mass true true false false p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true false) +
      mass true true false true p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true false) +
      mass true true true false p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true true) +
      mass true true true true p q r u (gOf g1 true) (kOf k01 k10 k11 true true) (lOf l001 l010 l011 l100 l101 l110 l111 true true true) := by decide +kernel

def fm (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (a b c d : Bool) (i : V) : ℕ :=
  mass a b c d (B H i) (C H G i) (D H G K i) (Ev H G K L i)
    (formEval G (baseG a)) (formEval K (baseK a b G)) (formEval L (baseL a b c G K))

theorem fourShare (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (Q : Formula 14)
    (cost : ∀ i, hraw H i + graw G i + kraw K i + lraw L i + qraw Q i ≤ 2)
    (cH : gh G + kh K + lh L + qh Q ≤ 2) (cG : kg K + lg L + qg Q ≤ 2) (cK : lk L + qk Q ≤ 2)
    (cL : ql Q ≤ 2)
    (lo : ∀ i : V, formEval Q (inQ H G K L (singleInput i)) = false)
    (hi : ∀ i j : V, i ≠ j → formEval Q (inQ H G K L (pairInput i j)) = true) : False := by
  classical
  have wl := widthLimits H G K L Q cost cH cG cK cL
  have hb (a b c d : Bool) : (Finset.univ.sum (fm H G K L a b c d)) ≤ room a b c d := by
    let I := Finset.univ.filter (active a b c d H G K L)
    have S : Finset.univ.sum (fm H G K L a b c d) = I.sum (fm H G K L a b c d) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro x _ hx
      have ex : ¬ active a b c d H G K L x := by simpa [I] using hx
      exact inactive _ _ _ ex
    rw [S]
    apply pack I (layers a b c d H G K L Q) (room a b c d)
    · intro i h
      have h' := (Finset.mem_filter.mp h).2
      have w := (wl a b c d i h').1
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) w)).trans
        (fitted _ _ _ _ _ _ _ _ _ _ _)
    · intro i h j h' hn
      exact rootSep a b c d H G K L Q i j (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2
        (lo i) (lo j) (hi i j hn)
  have hok : ∀ i a b c d, okP a b c d (B H i) (C H G i) (D H G K i) (Ev H G K L i)
      (formEval G (baseG a)) (formEval K (baseK a b G)) (formEval L (baseL a b c G K)) = true := by
    intro i a b c d
    unfold okP
    cases hact : act a b c d (B H i) (C H G i) (D H G K i) (Ev H G K L i)
    · rfl
    · rw [(wl a b c d i ((act_iff _ _ _ _ _ _ _ _).1 hact)).2]; rfl
  have each : ∀ i : V, 16 ≤ fm H G K L false false false false i +
      fm H G K L false false false true i +
      fm H G K L false false true false i +
      fm H G K L false false true true i +
      fm H G K L false true false false i +
      fm H G K L false true false true i +
      fm H G K L false true true false i +
      fm H G K L false true true true i +
      fm H G K L true false false false i +
      fm H G K L true false false true i +
      fm H G K L true false true false i +
      fm H G K L true false true true i +
      fm H G K L true true false false i +
      fm H G K L true true false true i +
      fm H G K L true true true false i +
      fm H G K L true true true true i := by
    intro i
    obtain ⟨g1, hg1⟩ : ∃ v, formEval G (baseG true) = v := ⟨_, rfl⟩
    obtain ⟨k01, hk01⟩ : ∃ v, formEval K (baseK false true G) = v := ⟨_, rfl⟩
    obtain ⟨k10, hk10⟩ : ∃ v, formEval K (baseK true false G) = v := ⟨_, rfl⟩
    obtain ⟨k11, hk11⟩ : ∃ v, formEval K (baseK true true G) = v := ⟨_, rfl⟩
    obtain ⟨l001, hl001⟩ : ∃ v, formEval L (baseL false false true G K) = v := ⟨_, rfl⟩
    obtain ⟨l010, hl010⟩ : ∃ v, formEval L (baseL false true false G K) = v := ⟨_, rfl⟩
    obtain ⟨l011, hl011⟩ : ∃ v, formEval L (baseL false true true G K) = v := ⟨_, rfl⟩
    obtain ⟨l100, hl100⟩ : ∃ v, formEval L (baseL true false false G K) = v := ⟨_, rfl⟩
    obtain ⟨l101, hl101⟩ : ∃ v, formEval L (baseL true false true G K) = v := ⟨_, rfl⟩
    obtain ⟨l110, hl110⟩ : ∃ v, formEval L (baseL true true false G K) = v := ⟨_, rfl⟩
    obtain ⟨l111, hl111⟩ : ∃ v, formEval L (baseL true true true G K) = v := ⟨_, rfl⟩
    have eG : ∀ a, formEval G (baseG a) = gOf g1 a := by
      intro a; cases a <;> simp [gOf, gzero, hg1]
    have eK : ∀ a b, formEval K (baseK a b G) = kOf k01 k10 k11 a b := by
      intro a b; cases a <;> cases b <;> simp [kOf, kzero, hk01, hk10, hk11]
    have eL : ∀ a b c, formEval L (baseL a b c G K) = lOf l001 l010 l011 l100 l101 l110 l111 a b c := by
      intro a b c
      cases a <;> cases b <;> cases c <;> simp [lOf, lzero, hl001, hl010, hl011, hl100, hl101, hl110, hl111]
    have h := hok i
    simp only [eG, eK, eL] at h
    simp only [fm, eG, eK, eL]
    exact total_mass _ _ _ _ g1 k01 k10 k11 l001 l010 l011 l100 l101 l110 l111 (by simp only [h, Bool.and_self])
  have add : 160 ≤ Finset.univ.sum (fm H G K L false false false false) +
      Finset.univ.sum (fm H G K L false false false true) +
      Finset.univ.sum (fm H G K L false false true false) +
      Finset.univ.sum (fm H G K L false false true true) +
      Finset.univ.sum (fm H G K L false true false false) +
      Finset.univ.sum (fm H G K L false true false true) +
      Finset.univ.sum (fm H G K L false true true false) +
      Finset.univ.sum (fm H G K L false true true true) +
      Finset.univ.sum (fm H G K L true false false false) +
      Finset.univ.sum (fm H G K L true false false true) +
      Finset.univ.sum (fm H G K L true false true false) +
      Finset.univ.sum (fm H G K L true false true true) +
      Finset.univ.sum (fm H G K L true true false false) +
      Finset.univ.sum (fm H G K L true true false true) +
      Finset.univ.sum (fm H G K L true true true false) +
      Finset.univ.sum (fm H G K L true true true true) := by
    simp only [← Finset.sum_add_distrib]
    have h1 : Finset.univ.sum (fun _ : V => (16:ℕ)) = 160 := by simp
    rw [← h1]
    exact Finset.sum_le_sum (fun i _ => each i)
  have h0000 := hb false false false false
  have h0001 := hb false false false true
  have h0010 := hb false false true false
  have h0011 := hb false false true true
  have h0100 := hb false true false false
  have h0101 := hb false true false true
  have h0110 := hb false true true false
  have h0111 := hb false true true true
  have h1000 := hb true false false false
  have h1001 := hb true false false true
  have h1010 := hb true false true false
  have h1011 := hb true false true true
  have h1100 := hb true true false false
  have h1101 := hb true true false true
  have h1110 := hb true true true false
  have h1111 := hb true true true true
  simp only [room] at h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111
  omega
end Pack

/-! ## Forest extraction: at most four shared subformulas, each read at most twice -/
namespace Extract
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound.SevenExtract (occ disjoinForest leaf graft
  occ_graft permOcc consOcc combineOcc overOcc lift liftEval liftOcc liftLast occLift occLiftLast)
open PNPFork.ThresholdTen.Pack (inG inK inL inQ hraw graw kraw lraw qraw gh kh lh qh kg lg qg lk qk ql)
abbrev Fn := Ten.BF
abbrev GateRun (ys : List Fn) (s : ℕ) (ws : List Fn) :=
  TR Ten.gF (fun k _ _ => MonoA k) ys s ws
def ev {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) (t : Formula n) : Fn :=
  fun x => formEval t (q x)
theorem graft_ev {n} (q : (Fin 10 → Bool) → Fin n → Bool) (k : Fin 4) (hk : MonoA k)
    (a b : Formula n) : ev q (graft k a b) = Ten.gF k (ev q a) (ev q b) := by
  rcases mono_cases k hk with rfl | rfl <;> rfl
theorem overEval {n} (ts : List (Formula n)) (q : (Fin 10 → Bool) → Fin n → Bool)
    (x : Fin 10 → Bool) : formEval (disjoinForest ts) (q x) = (ts.map (ev q)).any (fun f => f x) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [disjoinForest,formEval,List.any_cons,ev,ih]
theorem permAny {xs ys : List Fn} (h : xs.Perm ys) (x : Fin 10 → Bool) :
    xs.any (fun f => f x) = ys.any (fun f => f x) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨a,ha,hv⟩ => ⟨a,h.mem_iff.mp ha,hv⟩,
         fun ⟨a,ha,hv⟩ => ⟨a,h.mem_iff.mpr ha,hv⟩⟩
theorem plain {n} (q : (Fin 10 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
    (h : GateRun ys s ws) :
    ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws → ws.length = s + ys.length →
      ∃ t : Formula n, (∀ x, ev q t x = ys.any (fun f => f x)) ∧ ∀ i, formOcc t i = occ ts i := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws →
    ws.length = s + ys.length → ∃ t : Formula n,
    (∀ x, ev q t x = ys.any (fun f => f x)) ∧ ∀ i, formOcc t i = occ ts i) h ?_ ?_ ?_
  · intro ts hp _
    exact ⟨disjoinForest ts,fun x => (overEval ts q x).trans (permAny hp x),overOcc ts⟩
  · intro s xs zs hp _ ih ts hm hl
    exact ih ts (hm.trans hp.symm) (by rw [hp.length_eq]; exact hl)
  · intro s a b r k u hk hr ih ts hm hl
    have hn := TR.len hr
    simp only [List.length_append,List.length_replicate,List.length_cons] at hn hl
    obtain rfl : u = 0 := by omega
    obtain ⟨ta,t₁,hp1,rfl,h1⟩ := map_perm_cons (ev q) hm
    obtain ⟨tb,t₂,hp2,rfl,h2⟩ := map_perm_cons (ev q) h1
    obtain ⟨t,ht,ho⟩ := ih (graft k ta tb :: t₂)
      (by rw [List.map_cons,graft_ev q k hk]; exact h2.cons _)
      (by simp only [List.length_append,List.length_replicate]; omega)
    exact ⟨t,ht,fun i => (ho i).trans (combineOcc hp1 hp2 k i).symm⟩
def extended {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) (h : Formula n)
    (x : Fin 10 → Bool) : Fin (n+1) → Bool := Fin.snoc (q x) (ev q h x)
theorem mapLift {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) (ts : List (Formula n)) (h : Formula n) :
    (ts.map lift).map (ev (extended q h)) = ts.map (ev q) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [List.map_cons,ih]; rw [show ev (extended q h) (lift a) = ev q a from funext (fun x => liftEval a (q x) _)]
def Shared {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) (ys : List Fn) (ts : List (Formula n)) : Prop :=
  ∃ H : Formula n, ∃ P : Formula (n+1), (∀ x, formEval P (extended q H x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin n, formOcc P i.castSucc + formOcc H i = occ ts i) ∧ formOcc P (Fin.last n) ≤ 2
theorem oneShare {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
    (h : GateRun ys s ws) :
    ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws → s + ys.length ≤ ws.length + 1 → Shared q ys ts := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws →
    s + ys.length ≤ ws.length + 1 → Shared q ys ts) h ?_ ?_ ?_
  · intro ts hp _
    refine ⟨.nil,lift (disjoinForest ts),?_,?_,by rw [liftLast]; decide⟩
    · intro x
      exact (liftEval (disjoinForest ts) (q x) _).trans ((overEval ts q x).trans (permAny hp x))
    · intro i
      simp [liftOcc,formOcc,overOcc]
  · intro s xs zs hp _ ih ts hm hl
    exact ih ts (hm.trans hp.symm) (by rw [hp.length_eq]; exact hl)
  · intro s a b r k u hk hr ih ts hm hl
    have hn := TR.len hr
    simp only [List.length_append,List.length_replicate,List.length_cons] at hn hl
    obtain ⟨ta,t₁,hp1,rfl,h1⟩ := map_perm_cons (ev q) hm
    obtain ⟨tb,t₂,hp2,rfl,h2⟩ := map_perm_cons (ev q) h1
    let H := graft k ta tb
    have hH : ev q H = Ten.gF k (ev q ta) (ev q tb) := graft_ev q k hk ta tb
    have hu : u = 0 ∨ u = 1 := by omega
    rcases hu with rfl | rfl
    · obtain ⟨K,P,he,ho,hf⟩ := ih (H :: t₂)
        (by rw [List.map_cons,hH]; exact h2.cons _)
        (by simp only [List.length_append,List.length_replicate]; omega)
      exact ⟨K,P,he,fun i => (ho i).trans (combineOcc hp1 hp2 k i).symm,hf⟩
    · let leafZ := leaf (Fin.last n)
      let ts' := leafZ :: leafZ :: t₂.map lift
      have hez : ev (extended q H) leafZ = ev q H := by
        funext x
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have hmap : (ts'.map (ev (extended q H))).Perm
          (List.replicate (1+1) (Ten.gF k (ev q ta) (ev q tb)) ++ r) := by
        change (ev (extended q H) leafZ :: ev (extended q H) leafZ :: (t₂.map lift).map (ev (extended q H))).Perm _
        rw [hez,hH,mapLift]
        exact (h2.cons _).cons _
      obtain ⟨P,he,ho⟩ := plain (extended q H) hr ts' hmap (by
        simp only [List.length_append,List.length_replicate]; omega)
      refine ⟨H,P,he,?_,?_⟩
      · intro i
        rw [ho,combineOcc hp1 hp2 k i]
        simp only [ts',leafZ,leaf,consOcc,formOcc,H,(Ne.symm (Fin.castSucc_ne_last i)),Nat.zero_add,↓reduceIte]
        rw [occLift t₂ i]
        omega
      · rw [ho]; simp only [ts',leafZ,leaf,consOcc,formOcc,ite_true]; rw [occLiftLast t₂]

/-- Two shared subformulas over an arbitrary encoding `q` (generalizes merged `extractForest`). -/
def SharedTwo {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) (ys : List Fn) (ts : List (Formula n)) : Prop :=
  ∃ (G : Formula n) (K : Formula (n+1)) (Q : Formula (n+2)),
    (∀ x, formEval Q (extended (extended q G) K x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin n, formOcc G i + formOcc K i.castSucc + formOcc Q i.castSucc.castSucc = occ ts i) ∧
    formOcc K (Fin.last n) + formOcc Q (Fin.last n).castSucc ≤ 2 ∧ formOcc Q (Fin.last (n+1)) ≤ 2
theorem twoShareX {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
    (h : GateRun ys s ws) :
    ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws → s + ys.length ≤ ws.length + 2 →
      SharedTwo q ys ts := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws →
    s + ys.length ≤ ws.length + 2 → SharedTwo q ys ts) h ?_ ?_ ?_
  · intro ts hp _
    refine ⟨.nil,.nil,lift (lift (disjoinForest ts)),?_,?_,?_,?_⟩
    · intro x
      exact (liftEval _ (extended q .nil x) _).trans ((liftEval _ (q x) _).trans
        ((overEval ts q x).trans (permAny hp x)))
    · intro i
      simp [liftOcc,formOcc,overOcc]
    · simp only [formOcc,liftOcc,liftLast]; decide
    · simp only [liftLast]; decide
  · intro s xs zs hp _ ih ts hm hl
    exact ih ts (hm.trans hp.symm) (by rw [hp.length_eq]; exact hl)
  · intro s a b r k u hk hr ih ts hm hl
    have hn := TR.len hr
    simp only [List.length_append,List.length_replicate,List.length_cons] at hn hl
    obtain ⟨ta,t₁,hp1,rfl,h1⟩ := map_perm_cons (ev q) hm
    obtain ⟨tb,t₂,hp2,rfl,h2⟩ := map_perm_cons (ev q) h1
    let H := graft k ta tb
    have hH : ev q H = Ten.gF k (ev q ta) (ev q tb) := graft_ev q k hk ta tb
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu with rfl | rfl | rfl
    · obtain ⟨H',G,Q,he,ho,hb,hc⟩ := ih (H :: t₂)
        (by rw [List.map_cons,hH]; exact h2.cons _)
        (by simp only [List.length_append,List.length_replicate]; omega)
      exact ⟨H',G,Q,he,fun i => (ho i).trans (combineOcc hp1 hp2 k i).symm,hb,hc⟩
    · let z := leaf (Fin.last n)
      let ts' := z :: z :: t₂.map lift
      have ez : ev (extended q H) z = ev q H := by
        funext x
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have hm' : (ts'.map (ev (extended q H))).Perm
          (List.replicate (1+1) (Ten.gF k (ev q ta) (ev q tb)) ++ r) := by
        change (ev (extended q H) z :: ev (extended q H) z :: (t₂.map lift).map (ev (extended q H))).Perm _
        rw [ez,hH,mapLift]
        exact (h2.cons _).cons _
      obtain ⟨G,Q,he,ho,hg⟩ := oneShare (extended q H) hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      refine ⟨H,G,Q,he,?_,?_,hg⟩
      · intro i
        have u := ho i.castSucc
        rw [combineOcc hp1 hp2 k i,consOcc]
        simp only [ts',z,leaf,consOcc,formOcc,(Ne.symm (Fin.castSucc_ne_last i)),Nat.zero_add,occLift,↓reduceIte] at u
        change formOcc H i + formOcc G i.castSucc + formOcc Q i.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last n)
        simp only [ts',z,leaf,consOcc,formOcc,ite_true,occLiftLast] at u
        change formOcc G (Fin.last n) + formOcc Q (Fin.last n).castSucc ≤ 2
        omega
    · let G : Formula (n+1) := leaf (Fin.last n)
      let zH : Formula (n+2) := leaf (Fin.last n).castSucc
      let zG : Formula (n+2) := leaf (Fin.last (n+1))
      let ts' := zG :: zG :: zH :: (t₂.map lift).map lift
      let enc := extended (extended q H) G
      have gval (x : Fin 10 → Bool) : formEval G (extended q H x) = ev q H x := by
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have ezh : ev enc zH = ev q H := by
        funext x
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool)
          (Fin.last n).castSucc = _
        rw [Fin.snoc_castSucc]
        exact gval x
      have ezg : ev enc zG = ev q H := by
        funext x
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool) (Fin.last (n+1)) = _
        rw [Fin.snoc_last]
        exact gval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (2+1) (Ten.gF k (ev q ta) (ev q tb)) ++ r) := by
        change (ev enc zG :: ev enc zG :: ev enc zH :: ((t₂.map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,hH]
        unfold enc
        rw [mapLift,mapLift]
        exact ((h2.cons _).cons _).cons _
      obtain ⟨Q,he,ho⟩ := plain enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      refine ⟨H,G,Q,he,?_,?_,?_⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have no1 : (Fin.last n : Fin (n+1)) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
        have no2 : (Fin.last (n+1) : Fin (n+2)) ≠ i.castSucc.castSucc :=
          Ne.symm (Fin.castSucc_ne_last i.castSucc)
        have no3 : (Fin.last n).castSucc ≠ i.castSucc.castSucc := fun h => no1 (Fin.castSucc_inj.mp h)
        simp only [ho,ts',zH,zG,G,leaf,consOcc,formOcc,occLift,
          no1,no2,no3,Nat.zero_add,Nat.add_zero,H,↓reduceIte]
      · have non : (Fin.last (n+1) : Fin (n+2)) ≠ (Fin.last n).castSucc := Ne.symm (Fin.castSucc_ne_last _)
        simp only [G,zH,zG,leaf,ts',consOcc,formOcc,ho,occLift,occLiftLast,
          non,Nat.add_zero,Nat.zero_add,↓reduceIte]; decide
      · have non : (Fin.last n).castSucc ≠ (Fin.last (n+1) : Fin (n+2)) := Fin.castSucc_ne_last _
        simp only [zH,zG,leaf,ts',consOcc,formOcc,ho,occLiftLast,
          non,Nat.add_zero,↓reduceIte]; decide

/-- Three shared subformulas over an arbitrary encoding `q` (generalizes `ThresholdEight.Extract.extractForest3`). -/
def SharedThree {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) (ys : List Fn) (ts : List (Formula n)) : Prop :=
  ∃ (G : Formula n) (K : Formula (n+1)) (L : Formula (n+2)) (Q : Formula (n+3)),
    (∀ x, formEval Q (extended (extended (extended q G) K) L x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin n, formOcc G i + formOcc K i.castSucc + formOcc L i.castSucc.castSucc +
      formOcc Q i.castSucc.castSucc.castSucc = occ ts i) ∧
    formOcc K (Fin.last n) + formOcc L (Fin.last n).castSucc + formOcc Q (Fin.last n).castSucc.castSucc ≤ 2 ∧
    formOcc L (Fin.last (n+1)) + formOcc Q (Fin.last (n+1)).castSucc ≤ 2 ∧
    formOcc Q (Fin.last (n+2)) ≤ 2
theorem threeShareX {n : ℕ} (q : (Fin 10 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
    (h : GateRun ys s ws) :
    ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws → s + ys.length ≤ ws.length + 3 →
      SharedThree q ys ts := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula n), (ts.map (ev q)).Perm ws →
    s + ys.length ≤ ws.length + 3 → SharedThree q ys ts) h ?_ ?_ ?_
  · intro ts hp _
    refine ⟨.nil,.nil,.nil,lift (lift (lift (disjoinForest ts))),?_,?_,?_,?_,?_⟩
    · intro x
      exact (liftEval _ (extended (extended q .nil) .nil x) _).trans ((liftEval _ (extended q .nil x) _).trans
        ((liftEval _ (q x) _).trans ((overEval ts q x).trans (permAny hp x))))
    · intro i
      simp [liftOcc,formOcc,overOcc]
    · simp only [formOcc,liftOcc,liftLast]; decide
    · simp only [formOcc,liftOcc,liftLast]; decide
    · simp only [liftLast]; decide
  · intro s xs zs hp _ ih ts hm hl
    exact ih ts (hm.trans hp.symm) (by rw [hp.length_eq]; exact hl)
  · intro s a b r k u hk hr ih ts hm hl
    have hn := TR.len hr
    simp only [List.length_append,List.length_replicate,List.length_cons] at hn hl
    obtain ⟨ta,t₁,hp1,rfl,h1⟩ := map_perm_cons (ev q) hm
    obtain ⟨tb,t₂,hp2,rfl,h2⟩ := map_perm_cons (ev q) h1
    let H := graft k ta tb
    have hH : ev q H = Ten.gF k (ev q ta) (ev q tb) := graft_ev q k hk ta tb
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu with rfl | rfl | rfl | rfl
    · obtain ⟨H',G,K,Q,he,ho,hb,hc,hd⟩ := ih (H :: t₂)
        (by rw [List.map_cons,hH]; exact h2.cons _)
        (by simp only [List.length_append,List.length_replicate]; omega)
      exact ⟨H',G,K,Q,he,fun i => (ho i).trans (combineOcc hp1 hp2 k i).symm,hb,hc,hd⟩
    · let z := leaf (Fin.last n)
      let ts' := z :: z :: t₂.map lift
      have ez : ev (extended q H) z = ev q H := by
        funext x
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have hm' : (ts'.map (ev (extended q H))).Perm
          (List.replicate (1+1) (Ten.gF k (ev q ta) (ev q tb)) ++ r) := by
        change (ev (extended q H) z :: ev (extended q H) z :: (t₂.map lift).map (ev (extended q H))).Perm _
        rw [ez,hH,mapLift]
        exact (h2.cons _).cons _
      obtain ⟨G,K,Q,he,ho,hg,hq⟩ := twoShareX (extended q H) hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      refine ⟨H,G,K,Q,he,?_,?_,hg,hq⟩
      · intro i
        have u := ho i.castSucc
        rw [combineOcc hp1 hp2 k i,consOcc]
        simp only [ts',z,leaf,consOcc,formOcc,(Ne.symm (Fin.castSucc_ne_last i)),Nat.zero_add,occLift,
          ↓reduceIte] at u
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc Q i.castSucc.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last n)
        simp only [ts',z,leaf,consOcc,formOcc,ite_true,occLiftLast] at u
        change formOcc G (Fin.last n) + formOcc K (Fin.last n).castSucc +
          formOcc Q (Fin.last n).castSucc.castSucc ≤ 2
        omega
    · let G : Formula (n+1) := leaf (Fin.last n)
      let zH : Formula (n+2) := leaf (Fin.last n).castSucc
      let zG : Formula (n+2) := leaf (Fin.last (n+1))
      let ts' := zG :: zG :: zH :: (t₂.map lift).map lift
      let enc := extended (extended q H) G
      have gval (x : Fin 10 → Bool) : formEval G (extended q H x) = ev q H x := by
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have ezh : ev enc zH = ev q H := by
        funext x
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool)
          (Fin.last n).castSucc = _
        rw [Fin.snoc_castSucc]
        exact gval x
      have ezg : ev enc zG = ev q H := by
        funext x
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool) (Fin.last (n+1)) = _
        rw [Fin.snoc_last]
        exact gval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (2+1) (Ten.gF k (ev q ta) (ev q tb)) ++ r) := by
        change (ev enc zG :: ev enc zG :: ev enc zH :: ((t₂.map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,hH]
        unfold enc
        rw [mapLift,mapLift]
        exact ((h2.cons _).cons _).cons _
      obtain ⟨K,Q,he,ho,hq⟩ := oneShare enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have no1 : ∀ i : Fin n, (Fin.last n : Fin (n+1)) ≠ i.castSucc := fun i => Ne.symm (Fin.castSucc_ne_last i)
      have no2 : ∀ i : Fin n, (Fin.last (n+1) : Fin (n+2)) ≠ i.castSucc.castSucc :=
        fun i => Ne.symm (Fin.castSucc_ne_last i.castSucc)
      have no3 : ∀ i : Fin n, (Fin.last n).castSucc ≠ (i.castSucc.castSucc : Fin (n+2)) :=
        fun i h => no1 i (Fin.castSucc_inj.mp h)
      have non : (Fin.last (n+1) : Fin (n+2)) ≠ (Fin.last n).castSucc := Ne.symm (Fin.castSucc_ne_last _)
      refine ⟨H,G,K,Q,he,?_,?_,?_,hq⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have u := ho i.castSucc.castSucc
        simp only [ts',zH,zG,leaf,consOcc,formOcc,occLift,(no2 i),(no3 i),Nat.zero_add,↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,(no1 i),↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc Q i.castSucc.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last n).castSucc
        simp only [ts',zH,zG,leaf,consOcc,formOcc,non,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last n) = 1 := by simp only [G,leaf,formOcc,ite_true]
        change formOcc G (Fin.last n) + formOcc K (Fin.last n).castSucc +
          formOcc Q (Fin.last n).castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last (n+1))
        simp only [ts',zH,zG,leaf,consOcc,formOcc,(Ne.symm non),occLiftLast,
          Nat.add_zero,↓reduceIte] at u
        change formOcc K (Fin.last (n+1)) + formOcc Q (Fin.last (n+1)).castSucc ≤ 2
        omega
    · let G : Formula (n+1) := leaf (Fin.last n)
      let K : Formula (n+2) := leaf (Fin.last (n+1))
      let zH : Formula (n+3) := leaf (Fin.last n).castSucc.castSucc
      let zG : Formula (n+3) := leaf (Fin.last (n+1)).castSucc
      let zK : Formula (n+3) := leaf (Fin.last (n+2))
      let ts' := zK :: zK :: zG :: zH :: ((t₂.map lift).map lift).map lift
      let enc := extended (extended (extended q H) G) K
      have gval (x : Fin 10 → Bool) : formEval G (extended q H x) = ev q H x := by
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have kval (x : Fin 10 → Bool) : formEval K (extended (extended q H) G x) = ev q H x := by
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool) (Fin.last (n+1)) = _
        rw [Fin.snoc_last]
        exact gval x
      have ezh : ev enc zH = ev q H := by
        funext x
        change (Fin.snoc (extended (extended q H) G x) (ev (extended (extended q H) G) K x) :
          Fin (n+3) → Bool) (Fin.last n).castSucc.castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool)
          (Fin.last n).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (q x) (ev q H x) : Fin (n+1) → Bool) (Fin.last n) = _
        rw [Fin.snoc_last]
      have ezg : ev enc zG = ev q H := by
        funext x
        change (Fin.snoc (extended (extended q H) G x) (ev (extended (extended q H) G) K x) :
          Fin (n+3) → Bool) (Fin.last (n+1)).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended q H x) (ev (extended q H) G x) : Fin (n+2) → Bool) (Fin.last (n+1)) = _
        rw [Fin.snoc_last]
        exact gval x
      have ezk : ev enc zK = ev q H := by
        funext x
        change (Fin.snoc (extended (extended q H) G x) (ev (extended (extended q H) G) K x) :
          Fin (n+3) → Bool) (Fin.last (n+2)) = _
        rw [Fin.snoc_last]
        exact kval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (3+1) (Ten.gF k (ev q ta) (ev q tb)) ++ r) := by
        change (ev enc zK :: ev enc zK :: ev enc zG :: ev enc zH ::
          (((t₂.map lift).map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,ezk,hH]
        unfold enc
        rw [mapLift,mapLift,mapLift]
        exact (((h2.cons _).cons _).cons _).cons _
      obtain ⟨Q,he,ho⟩ := plain enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have m4 : (Fin.last (n+1) : Fin (n+2)) ≠ (Fin.last n).castSucc := Ne.symm (Fin.castSucc_ne_last _)
      have n1 : (Fin.last (n+2) : Fin (n+3)) ≠ (Fin.last n).castSucc.castSucc :=
        Ne.symm (Fin.castSucc_ne_last _)
      have n2 : (Fin.last (n+2) : Fin (n+3)) ≠ (Fin.last (n+1)).castSucc := Ne.symm (Fin.castSucc_ne_last _)
      have n3 : (Fin.last (n+1)).castSucc ≠ ((Fin.last n).castSucc.castSucc : Fin (n+3)) :=
        fun h => m4 (Fin.castSucc_inj.mp h)
      refine ⟨H,G,K,Q,he,?_,?_,?_,?_⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have no1 : (Fin.last n : Fin (n+1)) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
        have no2 : (Fin.last (n+1) : Fin (n+2)) ≠ i.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no3 : (Fin.last (n+2) : Fin (n+3)) ≠ i.castSucc.castSucc.castSucc :=
          Ne.symm (Fin.castSucc_ne_last _)
        have no4 : (Fin.last (n+1)).castSucc ≠ (i.castSucc.castSucc.castSucc : Fin (n+3)) :=
          fun h => no2 (Fin.castSucc_inj.mp h)
        have no5 : (Fin.last n).castSucc.castSucc ≠ (i.castSucc.castSucc.castSucc : Fin (n+3)) :=
          fun h => no1 (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
        have u := ho i.castSucc.castSucc.castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,occLift,no3,no4,no5,
          Nat.zero_add,↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,no1,↓reduceIte]
        have k0 : formOcc K i.castSucc.castSucc = 0 := by simp only [K,leaf,formOcc,no2,↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc Q i.castSucc.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last n).castSucc.castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,n1,n3,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last n) = 1 := by simp only [G,leaf,formOcc,ite_true]
        have k1 : formOcc K (Fin.last n).castSucc = 0 := by simp only [K,leaf,formOcc,m4,↓reduceIte]
        change formOcc G (Fin.last n) + formOcc K (Fin.last n).castSucc +
          formOcc Q (Fin.last n).castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last (n+1)).castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,n2,(Ne.symm n3),occLift,
          occLiftLast,Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have k1 : formOcc K (Fin.last (n+1)) = 1 := by simp only [K,leaf,formOcc,ite_true]
        change formOcc K (Fin.last (n+1)) + formOcc Q (Fin.last (n+1)).castSucc ≤ 2
        omega
      · have u := ho (Fin.last (n+2))
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,(Ne.symm n1),(Ne.symm n2),
          occLiftLast,Nat.add_zero,↓reduceIte] at u
        change formOcc Q (Fin.last (n+2)) ≤ 2
        omega

/-- Four shared subformulas H, G, K, L and top formula Q over the 10 inputs. -/
def Shared4 (ys : List Fn) (ts : List (Formula 10)) : Prop :=
  ∃ (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (Q : Formula 14),
    (∀ x, formEval Q (inQ H G K L x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin 10, hraw H i + graw G i + kraw K i + lraw L i + qraw Q i = occ ts i) ∧
    gh G + kh K + lh L + qh Q ≤ 2 ∧ kg K + lg L + qg Q ≤ 2 ∧ lk L + qk Q ≤ 2 ∧ ql Q ≤ 2
theorem extractForest4 {ys ws : List Fn} {s : ℕ} (h : GateRun ys s ws) :
    ∀ ts : List (Formula 10), (ts.map formEval).Perm ws → s + ys.length ≤ ws.length + 4 →
      Shared4 ys ts := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula 10), (ts.map formEval).Perm ws →
    s + ys.length ≤ ws.length + 4 → Shared4 ys ts) h ?_ ?_ ?_
  · intro ts hp _
    refine ⟨.nil,.nil,.nil,.nil,lift (lift (lift (lift (disjoinForest ts)))),?_,?_,?_,?_,?_,?_⟩
    · intro x
      exact (liftEval _ (inL .nil .nil .nil x) _).trans ((liftEval _ (inK .nil .nil x) _).trans
        ((liftEval _ (inG .nil x) _).trans ((liftEval _ x _).trans
        ((overEval ts id x).trans (permAny hp x)))))
    · intro i
      simp [hraw,graw,kraw,lraw,qraw,liftOcc,formOcc,overOcc]
    · simp only [gh,kh,lh,qh,formOcc,liftOcc,liftLast]; decide
    · simp only [kg,lg,qg,formOcc,liftOcc,liftLast]; decide
    · simp only [lk,qk,formOcc,liftOcc,liftLast]; decide
    · simp only [ql,liftLast]; decide
  · intro s xs zs hp _ ih ts hm hl
    exact ih ts (hm.trans hp.symm) (by rw [hp.length_eq]; exact hl)
  · intro s a b r k u hk hr ih ts hm hl
    have hn := TR.len hr
    simp only [List.length_append,List.length_replicate,List.length_cons] at hn hl
    obtain ⟨ta,t₁,hp1,rfl,h1⟩ := map_perm_cons formEval hm
    obtain ⟨tb,t₂,hp2,rfl,h2⟩ := map_perm_cons formEval h1
    let H := graft k ta tb
    have hH : formEval H = Ten.gF k (formEval ta) (formEval tb) := graft_ev id k hk ta tb
    have gval (G : Formula 11) (hG : G = leaf (Fin.last 10)) (x : Fin 10 → Bool) :
        formEval G (extended id H x) = formEval H x := by
      subst hG
      change (Fin.snoc x (formEval H x) : Fin 11 → Bool) (Fin.last 10) = _
      rw [Fin.snoc_last]
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨H',G,K,L,Q,he,ho,hb,hc,hd,he'⟩ := ih (H :: t₂)
        (by rw [List.map_cons,hH]; exact h2.cons _)
        (by simp only [List.length_append,List.length_replicate]; omega)
      exact ⟨H',G,K,L,Q,he,fun i => (ho i).trans (combineOcc hp1 hp2 k i).symm,hb,hc,hd,he'⟩
    · -- H read twice: three more shared subformulas above it
      let z := leaf (Fin.last 10)
      let ts' := z :: z :: t₂.map lift
      have ez : ev (extended id H) z = formEval H := by
        funext x
        change (Fin.snoc x (formEval H x) : Fin 11 → Bool) (Fin.last 10) = _
        rw [Fin.snoc_last]
      have hm' : (ts'.map (ev (extended id H))).Perm
          (List.replicate (1+1) (Ten.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev (extended id H) z :: ev (extended id H) z :: (t₂.map lift).map (ev (extended id H))).Perm _
        rw [ez,hH,mapLift]
        exact (h2.cons _).cons _
      obtain ⟨G,K,L,Q,he,ho,hg,hk,hl⟩ := threeShareX (extended id H) hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      refine ⟨H,G,K,L,Q,he,?_,?_,hg,hk,hl⟩
      · intro i
        have u := ho i.castSucc
        rw [combineOcc hp1 hp2 k i,consOcc]
        simp only [ts',z,leaf,consOcc,formOcc,(Ne.symm (Fin.castSucc_ne_last i)),Nat.zero_add,occLift,
          ↓reduceIte] at u
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc L i.castSucc.castSucc.castSucc + formOcc Q i.castSucc.castSucc.castSucc.castSucc =
          formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 10)
        simp only [ts',z,leaf,consOcc,formOcc,ite_true,occLiftLast] at u
        change formOcc G (Fin.last 10) + formOcc K (Fin.last 10).castSucc +
          formOcc L (Fin.last 10).castSucc.castSucc + formOcc Q (Fin.last 10).castSucc.castSucc.castSucc ≤ 2
        omega
    · -- H read three times: G is a copy of H, then two more shared subformulas
      let G : Formula 11 := leaf (Fin.last 10)
      let zH : Formula 12 := leaf (Fin.last 10).castSucc
      let zG : Formula 12 := leaf (Fin.last 11)
      let ts' := zG :: zG :: zH :: (t₂.map lift).map lift
      let enc := extended (extended id H) G
      have ezh : ev enc zH = formEval H := by
        funext x
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool)
          (Fin.last 10).castSucc = _
        rw [Fin.snoc_castSucc]
        exact gval G rfl x
      have ezg : ev enc zG = formEval H := by
        funext x
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool) (Fin.last 11) = _
        rw [Fin.snoc_last]
        exact gval G rfl x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (2+1) (Ten.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev enc zG :: ev enc zG :: ev enc zH :: ((t₂.map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,hH]
        unfold enc
        rw [mapLift,mapLift]
        exact ((h2.cons _).cons _).cons _
      obtain ⟨K,L,Q,he,ho,hk,hl⟩ := twoShareX enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have non : (Fin.last 11 : Fin 12) ≠ (Fin.last 10).castSucc := by decide
      refine ⟨H,G,K,L,Q,he,?_,?_,?_,hk,hl⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have no1 : (Fin.last 10 : Fin 11) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
        have no2 : (Fin.last 11 : Fin 12) ≠ i.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no3 : (Fin.last 10).castSucc ≠ (i.castSucc.castSucc : Fin 12) := fun h => no1 (Fin.castSucc_inj.mp h)
        have u := ho i.castSucc.castSucc
        simp only [ts',zH,zG,leaf,consOcc,formOcc,occLift,no2,no3,Nat.zero_add,↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,no1,↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc L i.castSucc.castSucc.castSucc + formOcc Q i.castSucc.castSucc.castSucc.castSucc =
          formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 10).castSucc
        simp only [ts',zH,zG,leaf,consOcc,formOcc,non,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last 10) = 1 := by simp only [G,leaf,formOcc,ite_true]
        change formOcc G (Fin.last 10) + formOcc K (Fin.last 10).castSucc +
          formOcc L (Fin.last 10).castSucc.castSucc + formOcc Q (Fin.last 10).castSucc.castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 11)
        simp only [ts',zH,zG,leaf,consOcc,formOcc,(Ne.symm non),occLiftLast,
          Nat.add_zero,↓reduceIte] at u
        change formOcc K (Fin.last 11) + formOcc L (Fin.last 11).castSucc +
          formOcc Q (Fin.last 11).castSucc.castSucc ≤ 2
        omega
    · -- H read four times: G a copy of H, K a copy of G, then one more shared subformula
      let G : Formula 11 := leaf (Fin.last 10)
      let K : Formula 12 := leaf (Fin.last 11)
      let zH : Formula 13 := leaf (Fin.last 10).castSucc.castSucc
      let zG : Formula 13 := leaf (Fin.last 11).castSucc
      let zK : Formula 13 := leaf (Fin.last 12)
      let ts' := zK :: zK :: zG :: zH :: ((t₂.map lift).map lift).map lift
      let enc := extended (extended (extended id H) G) K
      have kval (x : Fin 10 → Bool) : formEval K (extended (extended id H) G x) = formEval H x := by
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool) (Fin.last 11) = _
        rw [Fin.snoc_last]
        exact gval G rfl x
      have ezh : ev enc zH = formEval H := by
        funext x
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 10).castSucc.castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool)
          (Fin.last 10).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc x (formEval H x) : Fin 11 → Bool) (Fin.last 10) = _
        rw [Fin.snoc_last]
      have ezg : ev enc zG = formEval H := by
        funext x
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 11).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool) (Fin.last 11) = _
        rw [Fin.snoc_last]
        exact gval G rfl x
      have ezk : ev enc zK = formEval H := by
        funext x
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 12) = _
        rw [Fin.snoc_last]
        exact kval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (3+1) (Ten.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev enc zK :: ev enc zK :: ev enc zG :: ev enc zH ::
          (((t₂.map lift).map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,ezk,hH]
        unfold enc
        rw [mapLift,mapLift,mapLift]
        exact (((h2.cons _).cons _).cons _).cons _
      obtain ⟨L,Q,he,ho,hq⟩ := oneShare enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have m4 : (Fin.last 11 : Fin 12) ≠ (Fin.last 10).castSucc := by decide
      have n1 : (Fin.last 12 : Fin 13) ≠ (Fin.last 10).castSucc.castSucc := by decide
      have n2 : (Fin.last 12 : Fin 13) ≠ (Fin.last 11).castSucc := by decide
      have n3 : (Fin.last 11).castSucc ≠ ((Fin.last 10).castSucc.castSucc : Fin 13) := by decide
      refine ⟨H,G,K,L,Q,he,?_,?_,?_,?_,hq⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have no1 : (Fin.last 10 : Fin 11) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
        have no2 : (Fin.last 11 : Fin 12) ≠ i.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no3 : (Fin.last 12 : Fin 13) ≠ i.castSucc.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no4 : (Fin.last 11).castSucc ≠ (i.castSucc.castSucc.castSucc : Fin 13) :=
          fun h => no2 (Fin.castSucc_inj.mp h)
        have no5 : (Fin.last 10).castSucc.castSucc ≠ (i.castSucc.castSucc.castSucc : Fin 13) :=
          fun h => no1 (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
        have u := ho i.castSucc.castSucc.castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,occLift,no3,no4,no5,Nat.zero_add,↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,no1,↓reduceIte]
        have k0 : formOcc K i.castSucc.castSucc = 0 := by simp only [K,leaf,formOcc,no2,↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc L i.castSucc.castSucc.castSucc + formOcc Q i.castSucc.castSucc.castSucc.castSucc =
          formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 10).castSucc.castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,n1,n3,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last 10) = 1 := by simp only [G,leaf,formOcc,ite_true]
        have k1 : formOcc K (Fin.last 10).castSucc = 0 := by simp only [K,leaf,formOcc,m4,↓reduceIte]
        change formOcc G (Fin.last 10) + formOcc K (Fin.last 10).castSucc +
          formOcc L (Fin.last 10).castSucc.castSucc + formOcc Q (Fin.last 10).castSucc.castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 11).castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,n2,(Ne.symm n3),occLift,
          occLiftLast,Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have k1 : formOcc K (Fin.last 11) = 1 := by simp only [K,leaf,formOcc,ite_true]
        change formOcc K (Fin.last 11) + formOcc L (Fin.last 11).castSucc +
          formOcc Q (Fin.last 11).castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 12)
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,(Ne.symm n1),(Ne.symm n2),
          occLiftLast,Nat.add_zero,↓reduceIte] at u
        change formOcc L (Fin.last 12) + formOcc Q (Fin.last 12).castSucc ≤ 2
        omega
    · -- H read five times: G, K, L copies along a chain
      let G : Formula 11 := leaf (Fin.last 10)
      let K : Formula 12 := leaf (Fin.last 11)
      let L : Formula 13 := leaf (Fin.last 12)
      let zH : Formula 14 := leaf (Fin.last 10).castSucc.castSucc.castSucc
      let zG : Formula 14 := leaf (Fin.last 11).castSucc.castSucc
      let zK : Formula 14 := leaf (Fin.last 12).castSucc
      let zL : Formula 14 := leaf (Fin.last 13)
      let ts' := zL :: zL :: zK :: zG :: zH :: (((t₂.map lift).map lift).map lift).map lift
      let enc := extended (extended (extended (extended id H) G) K) L
      have kval (x : Fin 10 → Bool) : formEval K (extended (extended id H) G x) = formEval H x := by
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool) (Fin.last 11) = _
        rw [Fin.snoc_last]
        exact gval G rfl x
      have lval (x : Fin 10 → Bool) :
          formEval L (extended (extended (extended id H) G) K x) = formEval H x := by
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 12) = _
        rw [Fin.snoc_last]
        exact kval x
      have ezh : ev enc zH = formEval H := by
        funext x
        change (Fin.snoc (extended (extended (extended id H) G) K x)
          (ev (extended (extended (extended id H) G) K) L x) : Fin 14 → Bool)
          (Fin.last 10).castSucc.castSucc.castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 10).castSucc.castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool)
          (Fin.last 10).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc x (formEval H x) : Fin 11 → Bool) (Fin.last 10) = _
        rw [Fin.snoc_last]
      have ezg : ev enc zG = formEval H := by
        funext x
        change (Fin.snoc (extended (extended (extended id H) G) K x)
          (ev (extended (extended (extended id H) G) K) L x) : Fin 14 → Bool)
          (Fin.last 11).castSucc.castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 11).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 12 → Bool) (Fin.last 11) = _
        rw [Fin.snoc_last]
        exact gval G rfl x
      have ezk : ev enc zK = formEval H := by
        funext x
        change (Fin.snoc (extended (extended (extended id H) G) K x)
          (ev (extended (extended (extended id H) G) K) L x) : Fin 14 → Bool) (Fin.last 12).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 13 → Bool) (Fin.last 12) = _
        rw [Fin.snoc_last]
        exact kval x
      have ezl : ev enc zL = formEval H := by
        funext x
        change (Fin.snoc (extended (extended (extended id H) G) K x)
          (ev (extended (extended (extended id H) G) K) L x) : Fin 14 → Bool) (Fin.last 13) = _
        rw [Fin.snoc_last]
        exact lval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (4+1) (Ten.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev enc zL :: ev enc zL :: ev enc zK :: ev enc zG :: ev enc zH ::
          ((((t₂.map lift).map lift).map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,ezk,ezl,hH]
        unfold enc
        rw [mapLift,mapLift,mapLift,mapLift]
        exact ((((h2.cons _).cons _).cons _).cons _).cons _
      obtain ⟨Q,he,ho⟩ := plain enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have a1 : (Fin.last 11 : Fin 12) ≠ (Fin.last 10).castSucc := by decide
      have a2 : (Fin.last 12 : Fin 13) ≠ (Fin.last 10).castSucc.castSucc := by decide
      have a3 : (Fin.last 12 : Fin 13) ≠ (Fin.last 11).castSucc := by decide
      have b1 : (Fin.last 13 : Fin 14) ≠ (Fin.last 10).castSucc.castSucc.castSucc := by decide
      have b2 : (Fin.last 13 : Fin 14) ≠ (Fin.last 11).castSucc.castSucc := by decide
      have b3 : (Fin.last 13 : Fin 14) ≠ (Fin.last 12).castSucc := by decide
      have b4 : (Fin.last 12).castSucc ≠ ((Fin.last 10).castSucc.castSucc.castSucc : Fin 14) := by decide
      have b5 : (Fin.last 12).castSucc ≠ ((Fin.last 11).castSucc.castSucc : Fin 14) := by decide
      have b6 : (Fin.last 11).castSucc.castSucc ≠ ((Fin.last 10).castSucc.castSucc.castSucc : Fin 14) := by
        decide
      refine ⟨H,G,K,L,Q,he,?_,?_,?_,?_,?_⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have no1 : (Fin.last 10 : Fin 11) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
        have no2 : (Fin.last 11 : Fin 12) ≠ i.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no3 : (Fin.last 12 : Fin 13) ≠ i.castSucc.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no4 : (Fin.last 13 : Fin 14) ≠ i.castSucc.castSucc.castSucc.castSucc :=
          Ne.symm (Fin.castSucc_ne_last _)
        have no5 : (Fin.last 12).castSucc ≠ (i.castSucc.castSucc.castSucc.castSucc : Fin 14) :=
          fun h => no3 (Fin.castSucc_inj.mp h)
        have no6 : (Fin.last 11).castSucc.castSucc ≠ (i.castSucc.castSucc.castSucc.castSucc : Fin 14) :=
          fun h => no2 (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
        have no7 : (Fin.last 10).castSucc.castSucc.castSucc ≠ (i.castSucc.castSucc.castSucc.castSucc : Fin 14) :=
          fun h => no1 (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h)))
        have u := ho i.castSucc.castSucc.castSucc.castSucc
        simp only [ts',zH,zG,zK,zL,leaf,consOcc,formOcc,occLift,no4,no5,no6,no7,Nat.zero_add,
          ↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,no1,↓reduceIte]
        have k0 : formOcc K i.castSucc.castSucc = 0 := by simp only [K,leaf,formOcc,no2,↓reduceIte]
        have l0 : formOcc L i.castSucc.castSucc.castSucc = 0 := by simp only [L,leaf,formOcc,no3,↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc L i.castSucc.castSucc.castSucc + formOcc Q i.castSucc.castSucc.castSucc.castSucc =
          formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 10).castSucc.castSucc.castSucc
        simp only [ts',zH,zG,zK,zL,leaf,consOcc,formOcc,b1,b4,b6,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last 10) = 1 := by simp only [G,leaf,formOcc,ite_true]
        have k1 : formOcc K (Fin.last 10).castSucc = 0 := by simp only [K,leaf,formOcc,a1,↓reduceIte]
        have l1 : formOcc L (Fin.last 10).castSucc.castSucc = 0 := by
          simp only [L,leaf,formOcc,a2,↓reduceIte]
        change formOcc G (Fin.last 10) + formOcc K (Fin.last 10).castSucc +
          formOcc L (Fin.last 10).castSucc.castSucc + formOcc Q (Fin.last 10).castSucc.castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 11).castSucc.castSucc
        simp only [ts',zH,zG,zK,zL,leaf,consOcc,formOcc,b2,b5,(Ne.symm b6),occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have k1 : formOcc K (Fin.last 11) = 1 := by simp only [K,leaf,formOcc,ite_true]
        have l1 : formOcc L (Fin.last 11).castSucc = 0 := by simp only [L,leaf,formOcc,a3,↓reduceIte]
        change formOcc K (Fin.last 11) + formOcc L (Fin.last 11).castSucc +
          formOcc Q (Fin.last 11).castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 12).castSucc
        simp only [ts',zH,zG,zK,zL,leaf,consOcc,formOcc,b3,(Ne.symm b4),(Ne.symm b5),occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have l1 : formOcc L (Fin.last 12) = 1 := by simp only [L,leaf,formOcc,ite_true]
        change formOcc L (Fin.last 12) + formOcc Q (Fin.last 12).castSucc ≤ 2
        omega
      · have u := ho (Fin.last 13)
        simp only [ts',zH,zG,zK,zL,leaf,consOcc,formOcc,(Ne.symm b1),(Ne.symm b2),(Ne.symm b3),
          occLiftLast,Nat.add_zero,↓reduceIte] at u
        change formOcc Q (Fin.last 13) ≤ 2
        omega
theorem inputOcc (idx : List (Fin 10)) (i : Fin 10) : occ (idx.map leaf) i = idx.count i := by
  induction idx with
  | nil => rfl
  | cons j js ih => simp [consOcc,leaf,formOcc,List.count_cons,ih]; split_ifs <;> omega
theorem extract4 {ys : List Fn} {s} {idx : List (Fin 10)} (h : GateRun ys s (idx.map Ten.var))
    (hc : s + ys.length ≤ idx.length + 4) (hi : ∀ i, idx.count i ≤ 2) :
    ∃ (H : Formula 10) (G : Formula 11) (K : Formula 12) (L : Formula 13) (Q : Formula 14),
      (∀ x, formEval Q (inQ H G K L x) = ys.any (fun f => f x)) ∧
      (∀ i, hraw H i + graw G i + kraw K i + lraw L i + qraw Q i ≤ 2) ∧
      gh G + kh K + lh L + qh Q ≤ 2 ∧ kg K + lg L + qg Q ≤ 2 ∧ lk L + qk Q ≤ 2 ∧ ql Q ≤ 2 := by
  have hm : ((idx.map leaf).map formEval).Perm (idx.map Ten.var) := by
    rw [List.map_map]; exact List.Perm.refl _
  obtain ⟨H,G,K,L,Q,he,ho,hg,hk,hl,hq⟩ := extractForest4 h (idx.map leaf) hm (by simpa using hc)
  exact ⟨H,G,K,L,Q,he,fun i => (ho i).le.trans ((inputOcc idx i) ▸ hi i),hg,hk,hl,hq⟩
end Extract


/-! ## Ten inputs: single-use elimination, read-twice bound, induction -/
namespace Ten
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev MR (ys : List BF) (s : ℕ) (ws : List BF) : Prop := TR gF (fun k _ _ => MonoA k) ys s ws
def outF (ys : List BF) : BF := fun x => ys.any fun y => y x
def otop (x : Fin 10) : BF := fun p => decide (∃ i, i ≠ x ∧ p i = true)
theorem top_elim (O : BF) :
    ∀ (m : ℕ) (S : BF → Prop) (F : BF), (∀ w, S w → ∀ p, w p = true → O p = true) → F ≠ O →
      UC gF MonoA m (fun w => w = O ∨ S w) F → UC gF MonoA m S F
  | 0, S, F, _, hF, hu => by
    rcases hu with h | h
    · exact absurd h hF
    · exact h
  | m + 1, S, F, hS, hF, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (top_elim O m S F hS hF hu)
    · have hle : ∀ w, (w = O ∨ S w) → ∀ p, w p = true → O p = true := by
        rintro w (rfl | hw) p hp
        · exact hp
        · exact hS w hw p hp
      have free : (gF k a b = O ∨ S (gF k a b)) → UC gF MonoA (m + 1) S F := by
        intro hg
        refine Or.inl (top_elim O m S F hS hF (UC_monoS gF MonoA m _ _ F ?_ hu))
        rintro w (rfl | hw)
        · exact hg
        · exact hw
      by_cases hao : a = O
      · subst hao
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = b := by
            rw [gF_and]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact hb
        · have : gF 1 a b = a := by
            rw [gF_or]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact Or.inl rfl
      by_cases hbo : b = O
      · subst hbo
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = a := by
            rw [gF_and]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact ha
        · have : gF 1 a b = b := by
            rw [gF_or]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact Or.inl rfl
      have ha' : S a := ha.resolve_left hao
      have hb' : S b := hb.resolve_left hbo
      refine UC_gate k a b hk ha' hb' (top_elim O m _ F ?_ hF (UC_monoS gF MonoA m _ _ F ?_ hu))
      · rintro w (rfl | hw) p hp
        · rcases mono_cases k hk with rfl | rfl
          · rw [gF_and] at hp
            simp only [Bool.and_eq_true] at hp
            exact hS a ha' p hp.1
          · rw [gF_or] at hp
            simp only [Bool.or_eq_true] at hp
            rcases hp with hp | hp
            · exact hS a ha' p hp
            · exact hS b hb' p hp
        · exact hS w hw p hp
      · rintro w (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)
theorem outF_true (ys : List BF) (p : Fin 10 → Bool) :
    outF ys p = true ↔ ∃ y ∈ ys, y p = true := by
  simp [outF]
theorem outF_congr (ys : List BF) (p p' : Fin 10 → Bool) (h : ∀ y ∈ ys, y p = y p') :
    outF ys p = outF ys p' := by
  rw [Bool.eq_iff_iff, outF_true, outF_true]
  constructor
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [← h y hy]; exact hp⟩
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [h y hy]; exact hp⟩
theorem or_chain : ∀ (ys : List BF) (y : BF), MR [outF (y :: ys)] ys.length (y :: ys)
  | [], y => by
    have : outF [y] = y := funext fun x => by simp [outF]
    rw [this]
    exact TR.done
  | y2 :: rest, y => by
    have h := or_chain rest (gF 1 y y2)
    have e : outF (gF 1 y y2 :: rest) = outF (y :: y2 :: rest) :=
      funext fun x => by simp [outF, gF_or, Bool.or_assoc]
    rw [e] at h
    exact TR.step (r := rest) 1 0 (by simp [MonoA]) h
theorem complete_run (y0 : BF) (yt : List BF) {s : ℕ} {ws : List BF} (h : MR (y0 :: yt) s ws) :
    MR [outF (y0 :: yt)] (s + yt.length) ws := by
  refine TR.ind (P := fun s ws => MR [outF (y0 :: yt)] (s + yt.length) ws) h ?_ ?_ ?_
  · rw [Nat.zero_add]; exact or_chain yt y0
  · intro s xs zs hp _ ih; exact TR.perm hp ih
  · intro s a b r k u hc _ ih
    have e : s + 1 + yt.length = s + yt.length + 1 := by omega
    rw [e]
    exact TR.step k u hc ih
theorem frame (h0 : BF) {ys : List BF} {s : ℕ} {ws : List BF} (h : MR ys s ws) :
    MR (h0 :: ys) s (h0 :: ws) := by
  refine TR.ind (P := fun s ws => MR (h0 :: ys) s (h0 :: ws)) h TR.done ?_ ?_
  · intro s xs zs hp _ ih; exact TR.perm (hp.cons h0) ih
  · intro s a b r k u hc _ ih
    have p1 : (a :: b :: h0 :: r).Perm (h0 :: a :: b :: r) :=
      List.perm_middle (l₁ := [a, b])
    have p2 : (h0 :: (List.replicate (u + 1) (gF k a b) ++ r)).Perm
        (List.replicate (u + 1) (gF k a b) ++ h0 :: r) := List.perm_middle.symm
    exact TR.perm p1 (TR.step k u hc (TR.perm p2 ih))
def XI (x : Fin 10) (w : BF) : Prop := ∀ p b, w (Function.update p x b) = w p
def MonoF (w : BF) : Prop :=
  ∀ p q : Fin 10 → Bool, (∀ i, p i = true → q i = true) → w p = true → w q = true
def InvX (x : Fin 10) (w : BF) : Prop := XI x w ∧ MonoF w ∧ w (fun _ => false) = false
theorem InvX_gate {x : Fin 10} {k : Fin 4} (hk : MonoA k) {a b : BF} (ha : InvX x a)
    (hb : InvX x b) : InvX x (gF k a b) := by
  rcases mono_cases k hk with rfl | rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ && b _) = (a _ && b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_and] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨ha.2.1 p q hpq h.1, hb.2.1 p q hpq h.2⟩
    · show (a _ && b _) = false
      rw [ha.2.2]; rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ || b _) = (a _ || b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_or] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      exact h.imp (ha.2.1 p q hpq) (hb.2.1 p q hpq)
    · show (a _ || b _) = false
      rw [ha.2.2, hb.2.2]; rfl
theorem InvX_var {x m : Fin 10} (h : m ≠ x) : InvX x (var m) :=
  ⟨fun p v => by simp [var, Function.update_of_ne h], fun p q hpq hp => hpq m hp, rfl⟩
theorem mono_comm {k : Fin 4} (hk : MonoA k) (a b : BF) : gF k a b = gF k b a := by
  rcases mono_cases k hk with rfl | rfl
  · rw [gF_and, gF_and]; funext p; exact Bool.and_comm _ _
  · rw [gF_or, gF_or]; funext p; exact Bool.or_comm _ _
theorem upd_single_true (i x : Fin 10) :
    Function.update (singleInput i) x true = pairInput i x := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [pairInput]
  · simp [singleInput, pairInput, hm]
theorem single_eq_upd (x : Fin 10) :
    singleInput x = Function.update (fun _ => false) x true := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [singleInput]
  · simp [singleInput, hm]
theorem outF_rel (b' : BF) (p : Fin 10 → Bool) (hb : b' p = false) :
    ∀ (ys ys' : List BF), List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q) ys ys' →
      outF ys p = outF ys' p
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by
    have ih := outF_rel b' p hb _ _ t
    simp only [outF, List.any_cons] at ih ⊢
    rw [h p hb, ih]
def SUc (x : Fin 10) (y0 : BF) (yt : List BF) (s : ℕ) (r : List BF) : Prop :=
  ((if otop x ∈ r then 2 else 3) ≤ s + yt.length ∧
    ∀ S : BF → Prop, (∀ w ∈ r, S w) → S (otop x) →
      UC gF MonoA (s + yt.length - (if otop x ∈ r then 2 else 3)) S
        (rst x (outF (y0 :: yt)))) ∨
  ∃ (c : ℕ) (h0 : BF) (ys' : List BF) (s' : ℕ), s = s' + 1 ∧ ys'.length = yt.length + 1 ∧
    ThrL (fun _ => True) (outF (h0 :: ys')) ∧
    MR (h0 :: ys') s' (List.replicate (c + 1) (var x) ++ r)
theorem SU (x : Fin 10) (y0 : BF) (yt : List BF)
    (hF : ThrL (fun _ => True) (outF (y0 :: yt))) :
    ∀ (s : ℕ) (r : List BF), MR (y0 :: yt) s (var x :: r) → (∀ w ∈ r, InvX x w) →
      SUc x y0 yt s r := by
  intro s
  induction s with
  | zero =>
    intro r h _
    exfalso
    have hp := (TR.inv h).1 rfl
    have hm : var x ∈ y0 :: yt := hp.mem_iff.1 (by simp)
    have h1 : outF (y0 :: yt) (singleInput x) = true :=
      (outF_true _ _).2 ⟨var x, hm, by simp [var, singleInput]⟩
    rw [hF.1 x trivial] at h1
    exact Bool.noConfusion h1
  | succ s ih =>
    intro r h hinv
    obtain ⟨k, u, a, b, r₁, hk, hp, hr⟩ := (TR.inv h).2 s rfl
    have consume : ∀ b' : BF, r.Perm (b' :: r₁) → gF k a b = gF k (var x) b' →
        SUc x y0 yt (s + 1) r := by
      intro b' hrp hg
      unfold SUc
      rw [hg] at hr
      have hb' : InvX x b' := hinv b' (hrp.mem_iff.2 (by simp))
      have hr1 : ∀ w ∈ r₁, InvX x w := fun w hw => hinv w (hrp.mem_iff.2 (by simp [hw]))
      have sens : ∀ i, i ≠ x → gF k (var x) b' (pairInput i x) =
          gF k (var x) b' (singleInput i) → False := by
        intro i hi hgg
        have hd := TRF_det hr (pairInput i x) (singleInput i) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · rw [List.eq_of_mem_replicate hw]; exact hgg
          · rw [← upd_single_true]
            exact (hr1 w hw).1 _ _)
        have h2 := outF_congr _ _ _ hd
        rw [hF.1 i trivial, hF.2 i x trivial trivial hi] at h2
        exact Bool.noConfusion h2
      have hbx : ∀ i, i ≠ x → b' (pairInput i x) = b' (singleInput i) := fun i _ => by
        rw [← upd_single_true]; exact hb'.1 _ _
      have hv1 : ∀ i, var x (pairInput i x) = true := fun i => by simp [var, pairInput]
      have hv2 : ∀ i, i ≠ x → var x (singleInput i) = false := fun i hi => by
        simp [var, singleInput, Ne.symm hi]
      rcases mono_cases k hk with rfl | rfl
      · left
        have hone : ∀ i, i ≠ x → b' (singleInput i) = true := by
          intro i hi
          by_contra hc
          have hc' : b' (singleInput i) = false := by simpa using hc
          apply sens i hi
          rw [gF_and]
          show (var x _ && b' _) = (var x _ && b' _)
          rw [hbx i hi, hc', hv2 i hi]; simp
        have hbo : b' = otop x := by
          funext p
          rw [← hb'.1 p false]
          by_cases hex : ∃ i, i ≠ x ∧ p i = true
          · obtain ⟨i, hi, hpi⟩ := hex
            have : otop x p = true := by simp only [otop, decide_eq_true_eq]; exact ⟨i, hi, hpi⟩
            rw [this]
            refine hb'.2.1 (singleInput i) _ ?_ (hone i hi)
            intro m hm
            have : m = i := by simpa [singleInput] using hm
            subst this
            rw [Function.update_of_ne hi]; exact hpi
          · have : otop x p = false := by simp only [otop, decide_eq_false_iff_not]; exact hex
            rw [this]
            have hz : Function.update p x false = fun _ => false := by
              funext m
              by_cases hm : m = x
              · subst hm; simp
              · rw [Function.update_of_ne hm]
                by_contra hc
                exact hex ⟨m, hm, by simpa using hc⟩
            rw [hz]; exact hb'.2.2
        have hmem : otop x ∈ r := hrp.mem_iff.2 (by simp [hbo])
        have hdead : rst x (gF 0 (var x) b') = zF := by
          funext p
          show (var x _ && b' _) = false
          simp [var]
        have hc := complete_run y0 yt hr
        obtain ⟨hd1, hd2⟩ := pot_dead x (thr_rst_ne hF x) hc
        rw [dcount_rep] at hd1 hd2
        simp only [hdead, ite_true] at hd1 hd2
        simp only [hmem, ite_true]
        refine ⟨by omega, fun S hS _ => UC_le (by omega) (hd2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hdead) hwz
        · have : rst x w = w := funext fun p => (hr1 w hw).1 p false
          rw [this]
          exact hS w (hrp.mem_iff.2 (by simp [hw]))
      · right
        have hzero : ∀ i, b' (singleInput i) = false := by
          intro i
          by_cases hi : i = x
          · subst hi
            rw [single_eq_upd, hb'.1]; exact hb'.2.2
          · by_contra hc
            have hc' : b' (singleInput i) = true := by simpa using hc
            apply sens i hi
            rw [gF_or]
            show (var x _ || b' _) = (var x _ || b' _)
            rw [hbx i hi, hc', hv1 i]; simp
        have hrel : List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q)
            (List.replicate (u + 1) (gF 1 (var x) b') ++ r₁)
            (List.replicate (u + 1) (var x) ++ r₁) := by
          refine List.rel_append ?_ (List.forall₂_same.2 fun _ _ _ _ => rfl)
          generalize u + 1 = n
          induction n with
          | zero => exact List.Forall₂.nil
          | succ n ihn =>
            refine List.Forall₂.cons (fun q hq => ?_) ihn
            show (var x q || b' q) = var x q
            rw [hq]; simp
        obtain ⟨ys', hy, hrun⟩ := TR.rel (A := MonoA)
          (fun w w' => ∀ q, b' q = false → w q = w' q)
          (fun k a a' b b' ha hb q hq => by
            show zeroGate k (a q) (b q) = zeroGate k (a' q) (b' q)
            rw [ha q hq, hb q hq]) hr _ hrel
        refine ⟨u, b', ys', s, rfl, ?_, ⟨fun i _ => ?_, fun i j _ _ hij => ?_⟩, ?_⟩
        · have := hy.length_eq
          simpa using this.symm
        · have e := outF_rel b' (singleInput i) (hzero i) _ _ hy
          have h3 : outF (b' :: ys') (singleInput i) =
              (b' (singleInput i) || outF ys' (singleInput i)) := by simp [outF]
          rw [h3, hzero i, ← e, hF.1 i trivial]; rfl
        · have h3 : outF (b' :: ys') (pairInput i j) =
              (b' (pairInput i j) || outF ys' (pairInput i j)) := by simp [outF]
          rw [h3]
          cases hbp : b' (pairInput i j)
          · have e := outF_rel b' (pairInput i j) hbp _ _ hy
            rw [← e, hF.2 i j trivial trivial hij]; rfl
          · rfl
        · have p1 : (b' :: (List.replicate (u + 1) (var x) ++ r₁)).Perm
              (List.replicate (u + 1) (var x) ++ r) :=
            List.perm_middle.symm.trans (List.Perm.append_left _ hrp.symm)
          exact TR.perm p1 (frame b' hrun)
    by_cases hax : a = var x
    · subst hax
      exact consume b hp.cons_inv rfl
    by_cases hbx : b = var x
    · subst hbx
      have hp' : (var x :: r).Perm (var x :: a :: r₁) := hp.trans (List.Perm.swap _ _ _)
      exact consume a hp'.cons_inv (mono_comm hk a (var x))
    have hx1 : var x ∈ r₁ := by
      have : var x ∈ a :: b :: r₁ := hp.mem_iff.1 (by simp)
      simp only [List.mem_cons] at this
      rcases this with h1 | h1 | h1
      · exact absurd h1.symm hax
      · exact absurd h1.symm hbx
      · exact h1
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx1
    have hr2 : r.Perm (a :: b :: (l₁ ++ l₂)) := by
      have p1 : (a :: b :: (l₁ ++ var x :: l₂)).Perm (var x :: a :: b :: (l₁ ++ l₂)) :=
        List.perm_middle (l₁ := a :: b :: l₁)
      exact (hp.trans p1).cons_inv
    have ha : InvX x a := hinv a (hr2.mem_iff.2 (by simp))
    have hb : InvX x b := hinv b (hr2.mem_iff.2 (by simp))
    have hsub : ∀ w ∈ l₁ ++ l₂, w ∈ r := fun w hw => hr2.mem_iff.2 (by simp [List.mem_append.1 hw])
    have p2 : (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ var x :: l₂)).Perm
        (var x :: (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    have hinv2 : ∀ w ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂), InvX x w := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · rw [List.eq_of_mem_replicate hw]; exact InvX_gate hk ha hb
      · exact hinv w (hsub w hw)
    have hih := ih _ (TR.perm p2 hr) hinv2
    unfold SUc at hih ⊢
    rcases hih with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
    · left
      by_cases hgo : gF k a b = otop x
      · have hm : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) := by
          rw [hgo]; simp
        simp only [hm, ite_true] at hA1 hA2
        refine ⟨by split_ifs <;> omega, fun S hS hSo => ?_⟩
        refine UC_le (by split_ifs <;> omega) (hA2 S ?_ hSo)
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgo]; exact hSo
        · exact hS w (hsub w hw)
      · have hiff : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) → otop x ∈ r := by
          intro hm
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd (List.eq_of_mem_replicate hm).symm hgo
          · exact hsub _ hm
        have hcc : (if otop x ∈ r then 2 else 3) ≤
            (if otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) then 2 else 3) := by
          by_cases h1 : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂)
          · simp [h1, hiff h1]
          · simp only [h1, ite_false]; split_ifs <;> omega
        refine ⟨by omega, fun S hS hSo => ?_⟩
        have h1 := hA2 (fun w => w = gF k a b ∨ S w) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (List.eq_of_mem_replicate hw)
          · exact Or.inr (hS w (hsub w hw))) (Or.inr hSo)
        have h2 := UC_gate k a b hk (hS a (hr2.mem_iff.2 (by simp)))
          (hS b (hr2.mem_iff.2 (by simp))) h1
        exact UC_le (by omega) h2
    · right
      refine ⟨c, h0, ys', s' + 1, by omega, hl, hthr, ?_⟩
      have p3 : (List.replicate (c + 1) (var x) ++ r).Perm
          (a :: b :: (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) := by
        refine (List.Perm.append_left _ hr2).trans ?_
        exact List.perm_middle.trans (List.Perm.cons a List.perm_middle)
      have p4 : (List.replicate (c + 1) (var x) ++
          (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))).Perm
          (List.replicate (u + 1) (gF k a b) ++
            (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) :=
        List.perm_append_comm_assoc _ _ _
      subst hs'
      exact TR.perm p3.symm (TR.step k u hk (TR.perm p4 hrun))
theorem vars_list : ∀ (ws : List BF), (∀ w ∈ ws, ∃ i, w = var i) →
    ∃ idx : List (Fin 10), ws = idx.map var
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨i, rfl⟩ := h w (by simp)
    obtain ⟨idx, rfl⟩ := vars_list ws fun w hw => h w (by simp [hw])
    exact ⟨i :: idx, rfl⟩
theorem len_counts : ∀ (idx : List (Fin 10)),
    idx.length = idx.count 0 + idx.count 1 + idx.count 2 + idx.count 3 + idx.count 4 +
      idx.count 5 + idx.count 6 + idx.count 7 + idx.count 8 + idx.count 9
  | [] => rfl
  | j :: idx => by
    have ih := len_counts idx
    fin_cases j <;> simp <;> omega
theorem restrict_thr (p : Fin 10) (F : BF) (ht : ThrL (fun _ => True) F) :
    Nine.ThrL (fun _ => True) (proj p (rst p F)) := by
  have single : ∀ (p : Fin 10) (j : Fin 9),
      Function.update (p.insertNth false (singleInput j)) p false = singleInput (p.succAbove j) := by
    decide +kernel
  have pair : ∀ (p : Fin 10) (j k : Fin 9),
      Function.update (p.insertNth false (pairInput j k)) p false =
        pairInput (p.succAbove j) (p.succAbove k) := by
    decide +kernel
  refine ⟨fun j _ => ?_, fun j k _ _ hjk => ?_⟩
  · simpa only [proj,rst,single] using ht.1 (p.succAbove j) trivial
  · simpa only [proj,rst,pair] using ht.2 (p.succAbove j) (p.succAbove k)
      trivial trivial (fun eq => hjk (Fin.succAbove_right_injective eq))
/-- Setting one input to 0 leaves a 9-input function right on weights <= 2: at least 21 gates. -/
theorem nineLower10 (p : Fin 10) (F : BF) (ht : ThrL (fun _ => True) F) {k : Nat}
    (h : UC gF MonoA k (fun w => ∃ j, w = var (p.succAbove j)) (rst p F)) : 21 ≤ k := by
  have mapped := UC_map (G' := Nine.gF) (proj p) (fun _ _ _ => rfl)
    _ _ (fun w => ∃ i, w = Nine.var i) _
    (by rintro w ⟨i, rfl⟩; exact ⟨i, projVar p i⟩) h
  exact Nine.nineLower (restrict_thr p F ht) mapped
theorem count_le_dead (p : Fin 10) : ∀ idx : List (Fin 10), idx.count p ≤ dcount p (idx.map var)
  | [] => by simp [dcount]
  | j::js => by
    have ih := count_le_dead p js
    by_cases e : j=p
    · subst j
      simp [dcount_cons,rst_var_self,ih]
    · simp [e, dcount_cons]
      split <;> omega
/-- In a 23-gate circuit every input is read at most twice (23 - 21 = 2). -/
theorem atMostTwo (y : BF) (ys : List BF) (idx : List (Fin 10)) (s : Nat)
    (h : MR (y::ys) s (idx.map var)) (hsize : s+ys.length=23)
    (thr : ThrL (fun _ => True) (outF (y::ys))) (p : Fin 10) :
    idx.count p ≤ 2 := by
  have closed := complete_run y ys h
  obtain ⟨h1,h2⟩ := pot_dead p (thr_rst_ne thr p) closed
  have hh := h2 (fun w => ∃ j, w = var (p.succAbove j)) (by
    intro w hw hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    by_cases hi : i=p
    · subst i; exact False.elim (hz (rst_var_self p))
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j,by rw [rst_var_ne hi,hj]⟩)
  have bound := nineLower10 p _ thr hh
  have := count_le_dead p idx
  omega
/-- The read-twice case: 20 leaf reads and 24 = 20 + 4, so four excess shared reads. -/
def ImpossibleShared : Prop := ∀ (y : BF) (ys : List BF) (s : Nat) (idx : List (Fin 10)),
  MR (y::ys) s (idx.map var) → s+(y::ys).length ≤ idx.length+4 → (∀ i, idx.count i ≤ 2) →
  ThrL (fun _ => True) (outF (y::ys)) → False
theorem GS10 (one : ImpossibleShared) : ∀ (s : ℕ) (y0 : BF) (yt : List BF) (ws : List BF),
    MR (y0 :: yt) s ws → (∀ w ∈ ws, ∃ i, w = var i) → s + yt.length = 23 →
    ThrL (fun _ => True) (outF (y0 :: yt)) → False := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y0 yt ws h hw hs hF
    have hlen := TR.len h
    obtain ⟨idx, rfl⟩ := vars_list ws hw
    have hpres : ∀ i, i ∈ idx := by
      intro i
      by_contra hi
      obtain ⟨j, hj, -⟩ := ex_third i i
      have hd := TRF_det h (pairInput i j) (singleInput j) (by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        have : m ≠ i := fun e => hi (e ▸ hm)
        simp [var, pairInput, singleInput, this])
      have h2 := outF_congr _ _ _ hd
      rw [hF.1 j trivial, hF.2 i j trivial trivial (Ne.symm hj)] at h2
      exact Bool.noConfusion h2
    simp only [List.length_map, List.length_cons] at hlen
    by_cases hall : ∀ i, 2 ≤ idx.count i
    · have hc := len_counts idx
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      have h3 := hall 3
      have h4 := hall 4
      have h5 := hall 5
      have h6 := hall 6
      have h7 := hall 7
      have h8 := hall 8
      have h9 := hall 9
      apply one y0 yt s idx h _ (atMostTwo y0 yt idx s h hs hF) hF
      simp only [List.length_cons]
      omega
    · obtain ⟨x, hx⟩ := not_forall.1 hall
      have hx1 : idx.count x = 1 := by
        have := List.count_pos_iff.2 (hpres x)
        omega
      have hp : (idx.map var).Perm (var x :: (idx.erase x).map var) :=
        (List.perm_cons_erase (hpres x)).map var
      have hnx : x ∉ idx.erase x := by
        intro hm
        have := List.count_pos_iff.2 hm
        rw [List.count_erase_self] at this
        omega
      have hinv : ∀ w ∈ (idx.erase x).map var, InvX x w := by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        exact InvX_var fun e => hnx (e ▸ hm)
      have hsu := SU x y0 yt hF s _ (TR.perm hp h) hinv
      unfold SUc at hsu
      rcases hsu with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
      · have hno : otop x ∉ (idx.erase x).map var := by
          intro hm
          obtain ⟨m, -, he⟩ := List.mem_map.1 hm
          obtain ⟨j, hj1, hj2⟩ := ex_third m x
          have h5 := congrFun he (singleInput j)
          have h6 : var m (singleInput j) = false := by simp [var, singleInput, Ne.symm hj1]
          have h7 : otop x (singleInput j) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨j, hj2, by simp [singleInput]⟩
          rw [h6, h7] at h5
          exact Bool.noConfusion h5
        simp only [hno, ite_false] at hA1 hA2
        have h6 := hA2 (fun w => w = otop x ∨ ∃ j, w = var (x.succAbove j)) (by
          intro w hw'
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
          have hmx : m ≠ x := fun e => hnx (e ▸ hm)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hmx
          exact Or.inr ⟨j, by rw [hj]⟩) (Or.inl rfl)
        have h7 := top_elim (otop x) _ (fun w => ∃ j, w = var (x.succAbove j)) _ (by
          rintro w ⟨j, rfl⟩ p hp'
          simp only [otop, decide_eq_true_eq]
          exact ⟨x.succAbove j, Fin.succAbove_ne x j, hp'⟩) (by
          intro he
          have h8 := (thr_rst hF x).1 0
          rw [he] at h8
          have h9 : otop x (singleInput (x.succAbove 0)) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨x.succAbove 0, Fin.succAbove_ne x 0, by simp [singleInput]⟩
          rw [h9] at h8
          exact Bool.noConfusion h8) h6
        have hb := nineLower10 x _ hF h7
        omega
      · refine ih s' (by omega) h0 ys' _ hrun ?_ (by omega) hthr
        intro w hw'
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact ⟨x, List.eq_of_mem_replicate hw'⟩
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hw'
          exact ⟨m, rfl⟩
theorem mono_24 (one : ImpossibleShared) (s : Nat)
    (h : UC gF MonoA s (fun w => ∃ i, w = var i) target) : 24 ≤ s := by
  obtain ⟨u,hu,ws,hw,hr⟩ := to_run targetThr h
  have h23 := transfer 21 (A := MonoA) (fun f hf k hk => Nine.nineLower hf hk) hr hw
  by_contra he
  have eq : u=23 := by omega
  have ee : outF [target] = target := by funext x; simp [outF]
  exact GS10 one u target [] ws hr hw (by simp [eq]) (by rw [ee]; exact targetThr)
theorem sharedImpossible : ImpossibleShared := by
  intro y ys s idx run small count thr
  obtain ⟨H,G,K,L,Q,he,cost,hH,hG,hK,hL⟩ := Extract.extract4 run small count
  apply Pack.fourShare H G K L Q cost hH hG hK hL
  · intro i
    rw [he]
    exact thr.1 i trivial
  · intro i j hn
    rw [he]
    exact thr.2 i j trivial trivial hn
theorem monotoneLowerBound {s : ℕ} (h : UC gF MonoA s (fun w => ∃ i, w = var i) target) : 24 ≤ s :=
  mono_24 sharedImpossible s h

/-! ## From circuits to runs -/
def trueF : BF := fun _ => true
def memC (S : BF → Prop) (w : BF) := w = zF ∨ w = trueF ∨ S w
theorem monoGateForm (g : Gate) (W : List BF)
    (hop : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp))
    (hl : g.inputs.length ≤ 2) :
    gv g W = zF ∨ gv g W = trueF ∨
    (∃ a, (a ∈ W ∨ a = zF) ∧ gv g W = a) ∨
    (∃ k a b, MonoA k ∧ (a ∈ W ∨ a=zF) ∧ (b ∈ W ∨ b=zF) ∧ gv g W = gF k a b) := by
  rcases g with ⟨op,ins⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases ins with _|⟨i,_|⟨j,_|rest⟩⟩
  · rcases hop with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rcases hop with rfl|rfl <;> refine Or.inr (Or.inr (Or.inl ⟨_,getD_mem W i,?_⟩)) <;>
      funext x <;> simp [gv,GateOp.eval]
  · rcases hop with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr ⟨0,_,_,by simp [MonoA],getD_mem W i,getD_mem W j,
        funext (fun x => by simp [gv,gF,zeroGate,GateOp.eval])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1,_,_,by simp [MonoA],getD_mem W i,getD_mem W j,
        funext (fun x => by simp [gv,gF,zeroGate,GateOp.eval])⟩))
  · simp at hl
theorem monoNext {g W S} (hop : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hW : ∀ w ∈ W, memC S w) :
    memC S (gv g W) ∨ ∃ k a b, MonoA k ∧ S a ∧ S b ∧ gv g W = gF k a b := by
  have read (a) (ha : a ∈ W ∨ a = zF) : memC S a := ha.elim (hW _) (fun ha => Or.inl ha)
  rcases monoGateForm g W hop hl with q|q|⟨a,ha,q⟩|⟨k,a,b,hk,ha,hb,q⟩
  · exact Or.inl (Or.inl q)
  · exact Or.inl (Or.inr (Or.inl q))
  · rw [q]; exact Or.inl (read a ha)
  · rcases read a ha with e|e|sa
    · rw [q,e]
      rcases gF_zero_left k b with z|same
      · exact Or.inl (Or.inl z)
      · rw [same]; exact Or.inl (read b hb)
    · rw [q,e]
      rcases mono_cases k hk with rfl|rfl
      · have red : gF 0 trueF b = b := by funext x; simp [gF_and,trueF]
        rw [red]; exact Or.inl (read b hb)
      · have red : gF 1 trueF b = trueF := by funext x; simp [gF_or,trueF]
        exact Or.inl (Or.inr (Or.inl red))
    · rcases read b hb with e|e|sb
      · rw [q,e]
        rcases gF_zero_right k a with z|same
        · exact Or.inl (Or.inl z)
        · rw [same]; exact Or.inl (Or.inr (Or.inr sa))
      · rw [q,e]
        rcases mono_cases k hk with rfl|rfl
        · have red : gF 0 a trueF = a := by funext x; simp [gF_and,trueF]
          rw [red]; exact Or.inl (Or.inr (Or.inr sa))
        · have red : gF 1 a trueF = trueF := by funext x; simp [gF_or,trueF]
          exact Or.inl (Or.inr (Or.inl red))
      · exact Or.inr ⟨k,a,b,hk,sa,sb,q⟩
theorem monoTrans : ∀ (gs : List Gate) (W : List BF) (S : BF→Prop),
    (∀ g∈gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∀ w∈W, memC S w) → ∀ o : ℕ,
    memC (UC gF MonoA gs.length S) ((wiresF gs W).getD o zF)
  | [], W, S, _, hW, o => by
    rcases getD_mem W o with q|q
    · exact hW _ q
    · exact Or.inl q
  | g::gs,W,S,legal,hW,o => by
    have hg:=legal g (by simp)
    have hr: ∀ g∈gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 :=
      fun v hv => legal v (List.mem_cons_of_mem _ hv)
    rcases monoNext hg.1 hg.2 hW with free | ⟨k,a,b,hk,ha,hb,eq⟩
    · have th:=monoTrans gs (W++[gv g W]) S hr (by
        intro w hw; rcases List.mem_append.mp hw with old|new
        · exact hW _ old
        · rwa [List.mem_singleton.mp new]) o
      rcases th with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (UC_le (Nat.le_succ _) h))
    · have th:=monoTrans gs (W++[gv g W]) (fun w=>w=gF k a b ∨ S w) hr (by
        intro w hw; rcases List.mem_append.mp hw with old|new
        · exact (hW _ old).imp id (fun z => z.imp id Or.inr)
        · rw [List.mem_singleton.mp new]; exact Or.inr (Or.inr (Or.inl eq))) o
      rcases th with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (UC_gate k a b hk ha hb h))
theorem circuitLower (C : Circuit) (ok : Monotone2 C)
    (spec : ∀ x : Fin 10→Bool, C.eval (List.ofFn x) = target x) : 24 ≤ C.size := by
  have eq : (wiresF C.gates (List.ofFn var)).getD C.output zF = target := by
    funext x
    rw [← spec x, ← getD_map_x, ← wires_eq]
    simp only [Circuit.eval,Circuit.wires,List.map_ofFn]
    rfl
  have h := monoTrans C.gates (List.ofFn var) (fun w=>∃ i, w=var i) ok (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact Or.inr (Or.inr ⟨i,rfl⟩)) C.output
  rw [eq] at h
  rcases h with z|t|h
  · exact False.elim (thr_ne_zero targetThr z)
  · have bad := congrFun t (fun _ => false)
    exact Bool.noConfusion bad
  · exact monotoneLowerBound h
end Ten

/-! ## Main results -/
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- Monotone fan-in-2 circuits for "at least 2 of 10" need 24 gates. -/
theorem circuitTenLower (C : PEqualNP.CircuitLowerBounds.Circuit) (ok : PEqualNP.MetaComplexity.Monotone2 C)
    (spec : ∀ x : Fin 10 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) :
    24 ≤ C.size :=
  Ten.circuitLower C ok spec

/-- crown_10 >= 34: L-meta-18508 turns a crown representation with s gates into a monotone circuit with at most
s - 10 gates that is right on weights <= 2, hence on all inputs (`ThresholdEight.Crown.th2_extend`). -/
theorem crown10_ge34 : ∀ s : ℕ,
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 10 => decide (u ≠ v)) s → 34 ≤ s := by
  intro s h
  obtain ⟨C, hC, hsize, hpos, hneg⟩ := PEqualNP.Outside.L_meta_18508 10 s (by norm_num) h
  have := circuitTenLower C hC (PNPFork.ThresholdEight.Crown.th2_extend C hC hpos hneg)
  omega

theorem crown10_lower : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 10 => decide (u ≠ v)) 33 :=
  fun h => absurd (crown10_ge34 33 h) (by norm_num)

/-- crown_10 <= 34: merged L-meta-18262. -/
theorem crown10_upper : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 10 => decide (u ≠ v)) 34 :=
  PEqualNP.Outside.L_meta_18262

/-- M(10) = 24: some monotone circuit with 24 gates computes "at least 2 of 10" (crown_10 <= 34 through
`crown_iff_th2`), and none with fewer. -/
theorem m10_eq :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ 24 ∧
      ∀ x : Fin 10 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) ∧
    (∀ C : Circuit, Monotone2 C →
      (∀ x : Fin 10 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) → 24 ≤ C.size) :=
  ⟨(PEqualNP.MetaComplexity.CrownComposed.crown_iff_th2 10 24 (by norm_num)).1 crown10_upper,
   fun C ok spec => circuitTenLower C ok spec⟩

theorem repSize_crown10 : PEqualNP.Represents.repSize (fun u v : Fin 10 => decide (u ≠ v)) = 34 := by
  unfold PEqualNP.Represents.repSize
  apply le_antisymm
  · exact sInf_le ⟨34, by norm_num, crown10_upper⟩
  · apply le_sInf
    rintro b ⟨k, rfl, hk⟩
    exact_mod_cast crown10_ge34 k hk

end PNPFork.ThresholdTen

#print axioms PNPFork.ThresholdTen.circuitTenLower
#print axioms PNPFork.ThresholdTen.crown10_ge34
#print axioms PNPFork.ThresholdTen.crown10_lower
#print axioms PNPFork.ThresholdTen.crown10_upper
#print axioms PNPFork.ThresholdTen.m10_eq
#print axioms PNPFork.ThresholdTen.repSize_crown10
