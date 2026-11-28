import PEqualNP.Defs
import PEqualNP.Outside.L_meta_10393
import PEqualNP.Outside.L_meta_18508
import PEqualNP.Outside.L_meta_18183

/-!
# Monotone "at least 2 of 8" needs 19 gates; the 8 x 8 crown has representation size 27

Port of the hand-written monotone step of merged L-meta-10393 (6 -> 7 inputs) one size up (7 -> 8 inputs).

* `Base.M7`: the merged 7-input bound `ThresholdSixBound.Seven.monotoneLowerBound signedThirteen` (>= 16) for every
  monotone function that is right on weights <= 2.
* `Eight`: restriction of one input (`rst`, `proj`, `transfer`, `atMostTwo`, single-use `SU`, induction `GS7`).
  An 18-gate circuit reads each input at most twice (18 - 16 = 2).
* When every input is read exactly twice, the 16 leaf reads leave 3 excess shared reads (n = 7 had 2), so
  `Extract.extract3` produces a forest with three shared subformulas H, G, K (each read at most twice, a
  fan-out 3 or 4 node is encoded through copies) and a top formula Q.
* `Pack.threeShare`: Kraft/Hansel packing over the 8 patterns (a, b, c). The width bounds depend on the base
  constants G(0,1) and K(0,a,b) (`wb`), rooms sum to 252 and each input carries mass >= 32, and 8 * 32 = 256 > 252.
-/

namespace PNPFork.ThresholdEight
open PEqualNP.Outside.L_meta_10393_aux
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound.Leaf5459

/-! ## The merged 7-input bound for every function that is right on weights <= 2 -/
namespace Base

theorem uc_mono7 : ∀ m (S : Seven.BF → Prop) f, (∀ w, S w → Seven.MonoF w) →
    UC Seven.gF MonoA m S f → Seven.MonoF f
  | 0,_,f,hs,h => hs f h
  | m+1,S,f,hs,h => by
    rcases h with ho | ⟨k,a,b,hk,ha,hb,ho⟩
    · exact uc_mono7 m S f hs ho
    · refine uc_mono7 m _ f ?_ ho
      rintro w (rfl | hw)
      · intro x y hxy hx
        rcases mono_cases k hk with rfl | rfl
        · rw [Seven.gF_and] at hx ⊢
          exact Bool.and_eq_true_iff.mpr
            ⟨hs _ ha x y hxy (Bool.and_eq_true_iff.mp hx).1,hs _ hb x y hxy (Bool.and_eq_true_iff.mp hx).2⟩
        · rw [Seven.gF_or] at hx ⊢
          simp only [Bool.or_eq_true] at hx ⊢
          exact hx.imp (hs _ ha x y hxy) (hs _ hb x y hxy)
      · exact hs _ hw

theorem small7 : ∀ x : Fin 7 → Bool, Seven.target x = false →
    ∃ i : Fin 7, ∀ j, x j = true → singleInput i j = true := by decide +kernel

theorem large7 : ∀ x : Fin 7 → Bool, Seven.target x = true →
    ∃ i j : Fin 7, i ≠ j ∧ ∀ k, pairInput i j k = true → x k = true := by decide +kernel

/-- No 15-gate monotone run computes a 7-input function that is right on weights <= 2. -/
theorem M7 {f : Seven.BF} (h : Seven.ThrL (fun _ => True) f)
    (hu : UC Seven.gF MonoA 15 (fun w => ∃ i, w = Seven.var i) f) : False := by
  have mono := uc_mono7 15 _ f (by rintro w ⟨i,rfl⟩; exact fun _ _ hxy => hxy i) hu
  have ef : f = Seven.target := by
    funext x
    cases e : Seven.target x with
    | true =>
      obtain ⟨i,j,hn,p⟩ := large7 x e
      exact mono _ _ p (h.2 i j trivial trivial hn)
    | false =>
      obtain ⟨i,p⟩ := small7 x e
      cases v : f x with
      | false => rfl
      | true => exact Bool.noConfusion ((h.1 i trivial).symm.trans (mono _ _ p v))
  rw [ef] at hu
  have := Seven.monotoneLowerBound signedThirteen hu
  omega

end Base

/-! ## Eight inputs: functions, restriction, transfer to seven inputs -/
namespace Eight
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
abbrev BF := (Fin 8 → Bool) → Bool
def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)
def var (i : Fin 8) : BF := fun x => x i
def zF : BF := fun _ => false
def rst (p : Fin 8) (a : BF) : BF := fun x => a (Function.update x p false)
def ThrL (V : Fin 8 → Prop) (F : BF) : Prop :=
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
theorem upd_single {i p : Fin 8} (h : i ≠ p) :
    Function.update (singleInput i) p false = singleInput i := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [singleInput, Ne.symm h]
  · simp [Function.update_of_ne hm]
theorem upd_pair {i j p : Fin 8} (hi : i ≠ p) (hj : j ≠ p) :
    Function.update (pairInput i j) p false = pairInput i j := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [pairInput, Ne.symm hi, Ne.symm hj]
  · simp [Function.update_of_ne hm]
theorem rst_var_self (p : Fin 8) : rst p (var p) = zF :=
  funext fun x => by simp [rst, var, zF]
theorem rst_var_ne {i p : Fin 8} (h : i ≠ p) : rst p (var i) = var i :=
  funext fun x => by simp [rst, var, Function.update_of_ne h]
theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 8 → Bool) :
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
def dcount (p : Fin 8) (ws : List BF) : ℕ := ws.countP fun w => decide (rst p w = zF)
theorem dcount_cons (p : Fin 8) (a : BF) (l : List BF) :
    dcount p (a :: l) = dcount p l + if rst p a = zF then 1 else 0 := by
  simp [dcount, List.countP_cons]
theorem dcount_rep (p : Fin 8) (n : ℕ) (g : BF) (r : List BF) :
    dcount p (List.replicate n g ++ r) = (if rst p g = zF then n else 0) + dcount p r := by
  simp only [dcount, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all
theorem pot_dead {A : Fin 4 → Prop} (p : Fin 8) {F : BF} (hF : rst p F ≠ zF) {s : ℕ}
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
theorem ex_third : ∀ p q : Fin 8, ∃ r, r ≠ p ∧ r ≠ q := by decide
theorem thr_rst {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 8) :
    (∀ j, rst p F (singleInput (p.succAbove j)) = false) ∧
    (∀ j j', j ≠ j' → rst p F (pairInput (p.succAbove j) (p.succAbove j')) = true) := by
  refine ⟨fun j => ?_, fun j j' hj => ?_⟩
  · show F (Function.update (singleInput (p.succAbove j)) p false) = false
    rw [upd_single (Fin.succAbove_ne p j)]
    exact hF.1 _ trivial
  · show F (Function.update (pairInput (p.succAbove j) (p.succAbove j')) p false) = true
    rw [upd_pair (Fin.succAbove_ne p j) (Fin.succAbove_ne p j')]
    exact hF.2 _ _ trivial trivial fun h => hj (Fin.succAbove_right_injective h)
theorem thr_rst_ne {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 8) : rst p F ≠ zF := by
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
theorem getD_map_x (W : List BF) (i : ℕ) (x : Fin 8 → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zF) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl
theorem wires_eq (x : Fin 8 → Bool) : ∀ (gs : List Gate) (W : List BF),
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
def target (x : Fin 8 → Bool) : Bool := decide (2 ≤ (List.ofFn x).count true)
theorem targetThr : ThrL (fun _ => True) target := by
  constructor <;> decide +kernel
def proj (p : Fin 8) (w : BF) : Seven.BF := fun y => w (p.insertNth false y)
theorem projVar (p : Fin 8) (j : Fin 7) : proj p (var (p.succAbove j)) = Seven.var j := by
  funext y
  simp [proj, var, Seven.var]
theorem projectThr : ∀ p : Fin 8, Seven.ThrL (fun _ => True) (proj p (rst p target)) := by
  unfold Seven.ThrL
  decide +kernel
theorem transfer {A : Fin 4 → Prop} (low : ℕ)
    (lb : ∀ (f : Seven.BF), Seven.ThrL (fun _ => True) f →
      ∀ k : ℕ, UC Seven.gF A k (fun w => ∃ i, w = Seven.var i) f → low ≤ k)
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
    have mapped := UC_map (G' := Seven.gF) (proj p) (fun _ _ _ => rfl)
      _ _ (fun w => ∃ i, w = Seven.var i) _
      (by rintro w ⟨i, rfl⟩; exact ⟨i, projVar p i⟩) h3
    have hh := lb _ (projectThr p) _ mapped
    omega
end Eight

/-! ## Packing with three shared subformulas H, G, K and top formula Q -/
namespace Pack
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound.OneShare
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSeven (delta erase oval charged bot supB Below erase_eval
  erase_charge rcuts rcharge rsep wVar wLast belowBot belowLast belowX belowY sup_in sup_snoc delta_snoc val0 gap)

theorem ws1 (t : Formula 9) (i : Fin 8) (b : Bool) :
    wOcc (Fin.snoc (singleInput i) b) t =
      formOcc t i.castSucc + b.toNat * formOcc t (Fin.last 8) := by
  rw [wLast]
  congr 1
  rw [← wVar]
  have h : ∀ i : Fin 8, (Fin.snoc (singleInput i) false : Fin 9 → Bool) = singleInput i.castSucc := by
    decide +kernel
  rw [h]
theorem ws2 (t : Formula 10) (i : Fin 8) (b c : Bool) :
    wOcc (Fin.snoc (Fin.snoc (singleInput i) b) c) t =
      formOcc t i.castSucc.castSucc + b.toNat * formOcc t (Fin.last 8).castSucc +
      c.toNat * formOcc t (Fin.last 9) := by
  induction t with
  | nil => simp [wOcc,formOcc]
  | node a l r hl hr =>
    cases a with
    | inr op => simp only [wOcc,formOcc,hl,hr,Nat.mul_add]; omega
    | inl j =>
      generalize_proofs
      exact (show ∀ (i : Fin 8) (j : Fin 10) (b c : Bool),
        ((Fin.snoc (Fin.snoc (singleInput i) b) c : Fin 10 → Bool) j).toNat =
        (if j=i.castSucc.castSucc then 1 else 0) +
        b.toNat*(if j=(Fin.last 8).castSucc then 1 else 0) +
        c.toNat*(if j=Fin.last 9 then 1 else 0) by decide +kernel) i j b c
theorem ws3 (t : Formula 11) (i : Fin 8) (b c d : Bool) :
    wOcc (Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) b) c) d) t =
      formOcc t i.castSucc.castSucc.castSucc + b.toNat * formOcc t (Fin.last 8).castSucc.castSucc +
      c.toNat * formOcc t (Fin.last 9).castSucc + d.toNat * formOcc t (Fin.last 10) := by
  induction t with
  | nil => simp [wOcc,formOcc]
  | node a l r hl hr =>
    cases a with
    | inr op => simp only [wOcc,formOcc,hl,hr,Nat.mul_add]; omega
    | inl j =>
      generalize_proofs
      exact (show ∀ (i : Fin 8) (j : Fin 11) (b c d : Bool),
        ((Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) b) c) d : Fin 11 → Bool) j).toNat =
        (if j=i.castSucc.castSucc.castSucc then 1 else 0) +
        b.toNat*(if j=(Fin.last 8).castSucc.castSucc then 1 else 0) +
        c.toNat*(if j=(Fin.last 9).castSucc then 1 else 0) +
        d.toNat*(if j=Fin.last 10 then 1 else 0) by decide +kernel) i j b c d

abbrev V := Fin 8
abbrev X := V → Bool
def inG (H : Formula 8) (x : X) : Fin 9 → Bool := Fin.snoc x (formEval H x)
def inK (H : Formula 8) (G : Formula 9) (x : X) : Fin 10 → Bool :=
  Fin.snoc (inG H x) (formEval G (inG H x))
def inQ (H : Formula 8) (G : Formula 9) (K : Formula 10) (x : X) : Fin 11 → Bool :=
  Fin.snoc (inK H G x) (formEval K (inK H G x))
def B (H : Formula 8) (i : V) := formEval H (singleInput i)
def C (H : Formula 8) (G : Formula 9) (i : V) := formEval G (inG H (singleInput i))
def D (H : Formula 8) (G : Formula 9) (K : Formula 10) (i : V) := formEval K (inK H G (singleInput i))
def baseG (a : Bool) : Fin 9 → Bool := Fin.snoc bot a
def bG (a b : Bool) (G : Formula 9) : Bool := b || formEval G (baseG a)
def baseK (a b : Bool) (G : Formula 9) : Fin 10 → Bool := Fin.snoc (baseG a) (bG a b G)
def bK (a b c : Bool) (G : Formula 9) (K : Formula 10) : Bool := c || formEval K (baseK a b G)
def baseQ (a b c : Bool) (G : Formula 9) (K : Formula 10) : Fin 11 → Bool :=
  Fin.snoc (baseK a b G) (bK a b c G K)
def active (a b c : Bool) (H : Formula 8) (G : Formula 9) (K : Formula 10) (i : V) : Prop :=
  (a = true → B H i = true) ∧ (b = true → C H G i = true) ∧ (c = true → D H G K i = true)

theorem bg_ok {a : Bool} {H : Formula 8} {i : V} (ha : a = true → B H i = true) :
    Below (baseG a) (inG H (singleInput i)) :=
  belowLast (belowBot _) ha
theorem bc_ok {a b : Bool} {H : Formula 8} {G : Formula 9} {i : V} (ha : a = true → B H i = true)
    (hb : b = true → C H G i = true) : bG a b G = true → C H G i = true := by
  intro h
  have dis : b = true ∨ formEval G (baseG a) = true := by simpa [bG] using h
  rcases dis with h | h
  · exact hb h
  · exact monotone_eval G (bg_ok ha) h
theorem bk_ok {a b : Bool} {H : Formula 8} {G : Formula 9} {i : V} (ha : a = true → B H i = true)
    (hb : b = true → C H G i = true) : Below (baseK a b G) (inK H G (singleInput i)) :=
  belowLast (bg_ok ha) (bc_ok ha hb)
theorem bd_ok {a b c : Bool} {H : Formula 8} {G : Formula 9} {K : Formula 10} {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) : bK a b c G K = true → D H G K i = true := by
  intro h
  have dis : c = true ∨ formEval K (baseK a b G) = true := by simpa [bK] using h
  rcases dis with h | h
  · exact hc h
  · exact monotone_eval K (bk_ok ha hb) h
theorem bq_ok {a b c : Bool} {H : Formula 8} {G : Formula 9} {K : Formula 10} {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) : Below (baseQ a b c G K) (inQ H G K (singleInput i)) :=
  belowLast (bk_ok ha hb) (bd_ok ha hb hc)

def ch (a : Bool) (H : Formula 8) : List (V → Option Bool) :=
  if a then [] else rcuts bot singleInput H
def cg (a b : Bool) (H : Formula 8) (G : Formula 9) : List (V → Option Bool) :=
  if b then [] else rcuts (baseG a) (fun i => inG H (singleInput i)) G
def ck (a b c : Bool) (H : Formula 8) (G : Formula 9) (K : Formula 10) : List (V → Option Bool) :=
  if c then [] else rcuts (baseK a b G) (fun i => inK H G (singleInput i)) K
def cq (a b c : Bool) (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11) :
    List (V → Option Bool) :=
  rcuts (baseQ a b c G K) (fun i => inQ H G K (singleInput i)) Q
def layers (a b c : Bool) (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11) :=
  ch a H ++ cg a b H G ++ ck a b c H G K ++ cq a b c H G K Q

theorem rootSep (a b c : Bool) (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11)
    (i j : V) (iy : active a b c H G K i) (jy : active a b c H G K j)
    (loi : formEval Q (inQ H G K (singleInput i)) = false)
    (loj : formEval Q (inQ H G K (singleInput j)) = false)
    (hi : formEval Q (inQ H G K (pairInput i j)) = true) :
    FormulaSeparates (layers a b c H G K Q) i j := by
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
      · have se'' : supB (inQ H G K (singleInput i)) (inQ H G K (singleInput j)) =
            inQ H G K (pairInput i j) := by
          rw [inQ,inQ,inQ,sup_snoc,se',eK]; rfl
        obtain ⟨c',hc,ep⟩ := rsep (baseQ a b c G K) (fun k => inQ H G K (singleInput k)) Q i j
          (bq_ok iy.1 iy.2.1 iy.2.2) (bq_ok jy.1 jy.2.1 jy.2.2) (se'' ▸ hi) loi loj
        exact ⟨c',List.mem_append_right _ hc,ep⟩
      · change (D H G K i = true → formEval K (inK H G (pairInput i j)) = true) at k1
        change (D H G K j = true → formEval K (inK H G (pairInput i j)) = true) at k2
        have vals : D H G K i = false ∧ D H G K j = false ∧
            formEval K (inK H G (pairInput i j)) = true := gap _ _ _ k1 k2 eK
        have cc : c = false := by
          cases c
          · rfl
          · exact absurd (iy.2.2 rfl) (by simp [vals.1])
        obtain ⟨c',hc,ep⟩ := rsep (baseK a b G) (fun k => inK H G (singleInput k)) K i j
          (bk_ok iy.1 iy.2.1) (bk_ok jy.1 jy.2.1) (se' ▸ vals.2.2) vals.1 vals.2.1
        have mem : c' ∈ ck a b c H G K := by simpa [ck,cc] using hc
        exact ⟨c',List.mem_append_left _ (List.mem_append_right _ mem),ep⟩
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
      exact ⟨c',List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)),ep⟩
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
    exact ⟨c',List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem)),ep⟩

abbrev hraw (H : Formula 8) (i : V) := formOcc H i
abbrev graw (G : Formula 9) (i : V) := formOcc G i.castSucc
abbrev kraw (K : Formula 10) (i : V) := formOcc K i.castSucc.castSucc
abbrev qraw (Q : Formula 11) (i : V) := formOcc Q i.castSucc.castSucc.castSucc
abbrev gh (G : Formula 9) := formOcc G (Fin.last 8)
abbrev kh (K : Formula 10) := formOcc K (Fin.last 8).castSucc
abbrev qh (Q : Formula 11) := formOcc Q (Fin.last 8).castSucc.castSucc
abbrev kg (K : Formula 10) := formOcc K (Fin.last 9)
abbrev qg (Q : Formula 11) := formOcc Q (Fin.last 9).castSucc
abbrev qk (Q : Formula 11) := formOcc Q (Fin.last 10)

theorem deltaG (a : Bool) (H : Formula 8) (i : V) :
    (fun j => delta (baseG a j) (inG H (singleInput i) j)) =
      Fin.snoc (singleInput i) (delta a (B H i)) :=
  delta_snoc bot (singleInput i) a (B H i)
theorem deltaK (a b : Bool) (H : Formula 8) (G : Formula 9) (i : V) :
    (fun j => delta (baseK a b G j) (inK H G (singleInput i) j)) =
      Fin.snoc (Fin.snoc (singleInput i) (delta a (B H i))) (delta (bG a b G) (C H G i)) := by
  unfold baseK inK
  rw [delta_snoc, deltaG]
  rfl
theorem deltaQ (a b c : Bool) (H : Formula 8) (G : Formula 9) (K : Formula 10) (i : V) :
    (fun j => delta (baseQ a b c G K j) (inQ H G K (singleInput i) j)) =
      Fin.snoc (Fin.snoc (Fin.snoc (singleInput i) (delta a (B H i))) (delta (bG a b G) (C H G i)))
        (delta (bK a b c G K) (D H G K i)) := by
  unfold baseQ inQ
  rw [delta_snoc, deltaK]
  rfl

theorem chargeH (H : Formula 8) (i : V) :
    width (ch false H) i + (B H i).toNat ≤ hraw H i := by
  have h := rcharge bot singleInput H i (belowBot _)
  rw [val0] at h
  change width (rcuts bot singleInput H) i + (formEval H (singleInput i)).toNat ≤
    wOcc (singleInput i) H at h
  simpa [ch,B,wVar] using h
theorem chargeG {a : Bool} {H : Formula 8} (G : Formula 9) {i : V} (ha : a = true → B H i = true) :
    width (cg a false H G) i + (delta (formEval G (baseG a)) (C H G i)).toNat ≤
      graw G i + (delta a (B H i)).toNat * gh G := by
  have h := rcharge (baseG a) (fun k => inG H (singleInput k)) G i (bg_ok ha)
  rw [deltaG, ws1] at h
  exact h
theorem chargeK {a b : Bool} {H : Formula 8} {G : Formula 9} (K : Formula 10) {i : V}
    (ha : a = true → B H i = true) (hb : b = true → C H G i = true) :
    width (ck a b false H G K) i + (delta (formEval K (baseK a b G)) (D H G K i)).toNat ≤
      kraw K i + (delta a (B H i)).toNat * kh K + (delta (bG a b G) (C H G i)).toNat * kg K := by
  have h := rcharge (baseK a b G) (fun k => inK H G (singleInput k)) K i (bk_ok ha hb)
  rw [deltaK, ws2] at h
  exact h
theorem chargeQ {a b c : Bool} {H : Formula 8} {G : Formula 9} {K : Formula 10} (Q : Formula 11)
    {i : V} (ha : a = true → B H i = true) (hb : b = true → C H G i = true)
    (hc : c = true → D H G K i = true) :
    width (cq a b c H G K Q) i ≤ qraw Q i + (delta a (B H i)).toNat * qh Q +
      (delta (bG a b G) (C H G i)).toNat * qg Q + (delta (bK a b c G K) (D H G K i)).toNat * qk Q := by
  have h := rcharge (baseQ a b c G K) (fun k => inQ H G K (singleInput k)) Q i (bq_ok ha hb hc)
  rw [deltaQ, ws3] at h
  exact (Nat.le_add_right ..).trans h

theorem snoc_bot {n : ℕ} : (Fin.snoc (bot : Fin n → Bool) false : Fin (n+1) → Bool) = bot := by
  funext i
  induction i using Fin.lastCases <;> simp [bot]
theorem gzero (G : Formula 9) : formEval G (baseG false) = false := by
  have e : baseG false = bot := snoc_bot
  rw [e,val0]
theorem kzero (G : Formula 9) (K : Formula 10) : formEval K (baseK false false G) = false := by
  have e1 : bG false false G = false := by simp [bG, gzero]
  have e : baseK false false G = bot := by
    unfold baseK
    rw [e1]
    have e2 : baseG false = bot := snoc_bot
    rw [e2]
    exact snoc_bot
  rw [e,val0]

/-- Width bound for pattern (a,b,c): 2 + #fresh shared values - #dropped formulas with base value 0.
`g` = G at its base, `k` = K at its base. -/
def wb (a b c p q r g k : Bool) : ℕ :=
  2 + ((!a && p).toNat + (!b && !g && q).toNat + (!c && !k && r).toNat) -
    (a.toNat + (b && !g).toNat + (c && !k).toNat)

theorem arith {a b c p q r g k : Bool} {wH wG wK wQ hr gr kr qr gh kh qh kg qg qk : ℕ}
    (cost : hr + gr + kr + qr ≤ 2) (costH : gh + kh + qh ≤ 2) (costG : kg + qg ≤ 2) (costK : qk ≤ 2)
    (sa : a = true → p = true) (sb : (b || g) = true → q = true) (sc : (c || k) = true → r = true)
    (h : wH + p.toNat ≤ hr)
    (hg : wG + (delta g q).toNat ≤ gr + (delta a p).toNat * gh)
    (hk : wK + (delta k r).toNat ≤ kr + (delta a p).toNat * kh + (delta (b || g) q).toNat * kg)
    (hq : wQ ≤ qr + (delta a p).toNat * qh + (delta (b || g) q).toNat * qg +
      (delta (c || k) r).toNat * qk) :
    (if a then 0 else wH) + (if b then 0 else wG) + (if c then 0 else wK) + wQ ≤
      wb a b c p q r g k := by
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> cases g <;> cases k <;>
    simp [delta, wb] at * <;> omega

theorem widthLimits (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11)
    (cost : ∀ i, hraw H i + graw G i + kraw K i + qraw Q i ≤ 2)
    (costH : gh G + kh K + qh Q ≤ 2) (costG : kg K + qg Q ≤ 2) (costK : qk Q ≤ 2) :
    ∀ a b c i, active a b c H G K i → width (layers a b c H G K Q) i ≤
      wb a b c (B H i) (C H G i) (D H G K i) (formEval G (baseG a)) (formEval K (baseK a b G)) := by
  intro a b c i iy
  have h := chargeH H i
  have g := chargeG G iy.1
  have k := chargeK K iy.1 iy.2.1
  have q := chargeQ Q iy.1 iy.2.1 iy.2.2
  have sb := bc_ok iy.1 iy.2.1
  have sc := bd_ok iy.1 iy.2.1 iy.2.2
  have e : width (layers a b c H G K Q) i =
      (if a then 0 else width (ch false H) i) + (if b then 0 else width (cg a false H G) i) +
      (if c then 0 else width (ck a b false H G K) i) + width (cq a b c H G K Q) i := by
    simp only [layers, width, List.countP_append]
    cases a <;> cases b <;> cases c <;> rfl
  rw [e]
  exact arith (cost i) costH costG costK iy.1 sb sc h g k q

def room (a b c : Bool) : ℕ :=
  match a, b, c with
  | false, false, false => 128
  | false, false, true => 32
  | false, true, false => 32
  | false, true, true => 8
  | true, false, false => 32
  | true, false, true => 8
  | true, true, false => 8
  | true, true, true => 4
def mass (a b c p q r g k : Bool) : ℕ :=
  if ((!a || p) && (!b || q) && (!c || r)) = true then room a b c / 2 ^ wb a b c p q r g k else 0
theorem fitted (a b c p q r g k : Bool) :
    2 ^ wb a b c p q r g k * mass a b c p q r g k ≤ room a b c := by
  unfold mass
  split
  · exact Nat.mul_div_le _ _
  · simp
theorem inactive : ∀ a b c p q r g k : Bool,
    ¬ ((a = true → p = true) ∧ (b = true → q = true) ∧ (c = true → r = true)) →
    mass a b c p q r g k = 0 := by decide +kernel
theorem total_mass : ∀ p q r g1 k01 k10 k11 : Bool, 32 ≤
    mass false false false p q r false false + mass false false true p q r false false +
    mass false true false p q r false k01 + mass false true true p q r false k01 +
    mass true false false p q r g1 k10 + mass true false true p q r g1 k10 +
    mass true true false p q r g1 k11 + mass true true true p q r g1 k11 := by decide +kernel

def fm (H : Formula 8) (G : Formula 9) (K : Formula 10) (a b c : Bool) (i : V) : ℕ :=
  mass a b c (B H i) (C H G i) (D H G K i) (formEval G (baseG a)) (formEval K (baseK a b G))

theorem threeShare (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11)
    (cost : ∀ i, hraw H i + graw G i + kraw K i + qraw Q i ≤ 2)
    (costH : gh G + kh K + qh Q ≤ 2) (costG : kg K + qg Q ≤ 2) (costK : qk Q ≤ 2)
    (lo : ∀ i : V, formEval Q (inQ H G K (singleInput i)) = false)
    (hi : ∀ i j : V, i ≠ j → formEval Q (inQ H G K (pairInput i j)) = true) : False := by
  classical
  have hb (a b c : Bool) : (Finset.univ.sum (fm H G K a b c)) ≤ room a b c := by
    let I := Finset.univ.filter (active a b c H G K)
    have S : Finset.univ.sum (fm H G K a b c) = I.sum (fm H G K a b c) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro x _ hx
      have ex : ¬ active a b c H G K x := by simpa [I] using hx
      exact inactive a b c _ _ _ _ _ ex
    rw [S]
    apply pack I (layers a b c H G K Q) (room a b c)
    · intro i h
      have h' := (Finset.mem_filter.mp h).2
      have w := widthLimits H G K Q cost costH costG costK a b c i h'
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) w)).trans
        (fitted _ _ _ _ _ _ _ _)
    · intro i h j h' hn
      exact rootSep a b c H G K Q i j (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2
        (lo i) (lo j) (hi i j hn)
  have each : ∀ i : V, 32 ≤ fm H G K false false false i + fm H G K false false true i +
      fm H G K false true false i + fm H G K false true true i + fm H G K true false false i +
      fm H G K true false true i + fm H G K true true false i + fm H G K true true true i := by
    intro i
    simp only [fm, gzero, kzero]
    exact total_mass _ _ _ _ _ _ _
  have add : 256 ≤ Finset.univ.sum (fm H G K false false false) + Finset.univ.sum (fm H G K false false true) +
      Finset.univ.sum (fm H G K false true false) + Finset.univ.sum (fm H G K false true true) +
      Finset.univ.sum (fm H G K true false false) + Finset.univ.sum (fm H G K true false true) +
      Finset.univ.sum (fm H G K true true false) + Finset.univ.sum (fm H G K true true true) := by
    simp only [← Finset.sum_add_distrib]
    have h1 : Finset.univ.sum (fun _ : V => (32:ℕ)) = 256 := by simp
    rw [← h1]
    exact Finset.sum_le_sum (fun i _ => each i)
  have h000 := hb false false false
  have h001 := hb false false true
  have h010 := hb false true false
  have h011 := hb false true true
  have h100 := hb true false false
  have h101 := hb true false true
  have h110 := hb true true false
  have h111 := hb true true true
  simp only [room] at h000 h001 h010 h011 h100 h101 h110 h111
  omega
end Pack

/-! ## Forest extraction: at most three shared subformulas, each read at most twice -/
namespace Extract
open PEqualNP.Outside.L_meta_10393_aux.ThresholdSixBound.SevenExtract (occ disjoinForest leaf graft
  occ_graft permOcc consOcc combineOcc overOcc lift liftEval liftOcc liftLast occLift occLiftLast)
open PNPFork.ThresholdEight.Pack (inG inK inQ hraw graw kraw qraw gh kh qh kg qg qk)
abbrev Fn := Eight.BF
abbrev GateRun (ys : List Fn) (s : ℕ) (ws : List Fn) :=
  TR Eight.gF (fun k _ _ => MonoA k) ys s ws
def ev {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) (t : Formula n) : Fn :=
  fun x => formEval t (q x)
theorem graft_ev {n} (q : (Fin 8 → Bool) → Fin n → Bool) (k : Fin 4) (hk : MonoA k)
    (a b : Formula n) : ev q (graft k a b) = Eight.gF k (ev q a) (ev q b) := by
  rcases mono_cases k hk with rfl | rfl <;> rfl
theorem overEval {n} (ts : List (Formula n)) (q : (Fin 8 → Bool) → Fin n → Bool)
    (x : Fin 8 → Bool) : formEval (disjoinForest ts) (q x) = (ts.map (ev q)).any (fun f => f x) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [disjoinForest,formEval,List.any_cons,ev,ih]
theorem permAny {xs ys : List Fn} (h : xs.Perm ys) (x : Fin 8 → Bool) :
    xs.any (fun f => f x) = ys.any (fun f => f x) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨a,ha,hv⟩ => ⟨a,h.mem_iff.mp ha,hv⟩,
         fun ⟨a,ha,hv⟩ => ⟨a,h.mem_iff.mpr ha,hv⟩⟩
theorem plain {n} (q : (Fin 8 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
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
def extended {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) (h : Formula n)
    (x : Fin 8 → Bool) : Fin (n+1) → Bool := Fin.snoc (q x) (ev q h x)
theorem mapLift {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) (ts : List (Formula n)) (h : Formula n) :
    (ts.map lift).map (ev (extended q h)) = ts.map (ev q) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [List.map_cons,ih]; rw [show ev (extended q h) (lift a) = ev q a from funext (fun x => liftEval a (q x) _)]
def Shared {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) (ys : List Fn) (ts : List (Formula n)) : Prop :=
  ∃ H : Formula n, ∃ P : Formula (n+1), (∀ x, formEval P (extended q H x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin n, formOcc P i.castSucc + formOcc H i = occ ts i) ∧ formOcc P (Fin.last n) ≤ 2
theorem oneShare {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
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
    have hH : ev q H = Eight.gF k (ev q ta) (ev q tb) := graft_ev q k hk ta tb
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
          (List.replicate (1+1) (Eight.gF k (ev q ta) (ev q tb)) ++ r) := by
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
def SharedTwo {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) (ys : List Fn) (ts : List (Formula n)) : Prop :=
  ∃ (G : Formula n) (K : Formula (n+1)) (Q : Formula (n+2)),
    (∀ x, formEval Q (extended (extended q G) K x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin n, formOcc G i + formOcc K i.castSucc + formOcc Q i.castSucc.castSucc = occ ts i) ∧
    formOcc K (Fin.last n) + formOcc Q (Fin.last n).castSucc ≤ 2 ∧ formOcc Q (Fin.last (n+1)) ≤ 2
theorem twoShareX {n : ℕ} (q : (Fin 8 → Bool) → Fin n → Bool) {ys ws : List Fn} {s : ℕ}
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
    have hH : ev q H = Eight.gF k (ev q ta) (ev q tb) := graft_ev q k hk ta tb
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
          (List.replicate (1+1) (Eight.gF k (ev q ta) (ev q tb)) ++ r) := by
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
      have gval (x : Fin 8 → Bool) : formEval G (extended q H x) = ev q H x := by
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
          (List.replicate (2+1) (Eight.gF k (ev q ta) (ev q tb)) ++ r) := by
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

/-- Three shared subformulas H, G, K and top formula Q over the 8 inputs. -/
def Shared3 (ys : List Fn) (ts : List (Formula 8)) : Prop :=
  ∃ (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11),
    (∀ x, formEval Q (inQ H G K x) = ys.any (fun f => f x)) ∧
    (∀ i : Fin 8, hraw H i + graw G i + kraw K i + qraw Q i = occ ts i) ∧
    gh G + kh K + qh Q ≤ 2 ∧ kg K + qg Q ≤ 2 ∧ qk Q ≤ 2
theorem extractForest3 {ys ws : List Fn} {s : ℕ} (h : GateRun ys s ws) :
    ∀ ts : List (Formula 8), (ts.map formEval).Perm ws → s + ys.length ≤ ws.length + 3 →
      Shared3 ys ts := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula 8), (ts.map formEval).Perm ws →
    s + ys.length ≤ ws.length + 3 → Shared3 ys ts) h ?_ ?_ ?_
  · intro ts hp _
    refine ⟨.nil,.nil,.nil,lift (lift (lift (disjoinForest ts))),?_,?_,?_,?_,?_⟩
    · intro x
      exact (liftEval _ (inK .nil .nil x) _).trans ((liftEval _ (inG .nil x) _).trans
        ((liftEval _ x _).trans ((overEval ts id x).trans (permAny hp x))))
    · intro i
      simp [hraw,graw,kraw,qraw,liftOcc,formOcc,overOcc]
    · simp only [gh,kh,qh,formOcc,liftOcc,liftLast]; decide
    · simp only [kg,qg,formOcc,liftOcc,liftLast]; decide
    · simp only [qk,liftLast]; decide
  · intro s xs zs hp _ ih ts hm hl
    exact ih ts (hm.trans hp.symm) (by rw [hp.length_eq]; exact hl)
  · intro s a b r k u hk hr ih ts hm hl
    have hn := TR.len hr
    simp only [List.length_append,List.length_replicate,List.length_cons] at hn hl
    obtain ⟨ta,t₁,hp1,rfl,h1⟩ := map_perm_cons formEval hm
    obtain ⟨tb,t₂,hp2,rfl,h2⟩ := map_perm_cons formEval h1
    let H := graft k ta tb
    have hH : formEval H = Eight.gF k (formEval ta) (formEval tb) := graft_ev id k hk ta tb
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu with rfl | rfl | rfl | rfl
    · obtain ⟨H',G,K,Q,he,ho,hb,hc,hd⟩ := ih (H :: t₂)
        (by rw [List.map_cons,hH]; exact h2.cons _)
        (by simp only [List.length_append,List.length_replicate]; omega)
      exact ⟨H',G,K,Q,he,fun i => (ho i).trans (combineOcc hp1 hp2 k i).symm,hb,hc,hd⟩
    · -- H read twice: two more shared subformulas above it
      let z := leaf (Fin.last 8)
      let ts' := z :: z :: t₂.map lift
      have ez : ev (extended id H) z = formEval H := by
        funext x
        change (Fin.snoc x (formEval H x) : Fin 9 → Bool) (Fin.last 8) = _
        rw [Fin.snoc_last]
      have hm' : (ts'.map (ev (extended id H))).Perm
          (List.replicate (1+1) (Eight.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev (extended id H) z :: ev (extended id H) z :: (t₂.map lift).map (ev (extended id H))).Perm _
        rw [ez,hH,mapLift]
        exact (h2.cons _).cons _
      obtain ⟨G,K,Q,he,ho,hg,hq⟩ := twoShareX (extended id H) hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      refine ⟨H,G,K,Q,he,?_,?_,hg,hq⟩
      · intro i
        have u := ho i.castSucc
        rw [combineOcc hp1 hp2 k i,consOcc]
        simp only [ts',z,leaf,consOcc,formOcc,(Ne.symm (Fin.castSucc_ne_last i)),Nat.zero_add,occLift,↓reduceIte] at u
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc Q i.castSucc.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 8)
        simp only [ts',z,leaf,consOcc,formOcc,ite_true,occLiftLast] at u
        change formOcc G (Fin.last 8) + formOcc K (Fin.last 8).castSucc +
          formOcc Q (Fin.last 8).castSucc.castSucc ≤ 2
        omega
    · -- H read three times: G is a copy of H, then one more shared subformula K
      let G : Formula 9 := leaf (Fin.last 8)
      let zH : Formula 10 := leaf (Fin.last 8).castSucc
      let zG : Formula 10 := leaf (Fin.last 9)
      let ts' := zG :: zG :: zH :: (t₂.map lift).map lift
      let enc := extended (extended id H) G
      have gval (x : Fin 8 → Bool) : formEval G (extended id H x) = formEval H x := by
        change (Fin.snoc x (formEval H x) : Fin 9 → Bool) (Fin.last 8) = _
        rw [Fin.snoc_last]
      have ezh : ev enc zH = formEval H := by
        funext x
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 10 → Bool)
          (Fin.last 8).castSucc = _
        rw [Fin.snoc_castSucc]
        exact gval x
      have ezg : ev enc zG = formEval H := by
        funext x
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 10 → Bool) (Fin.last 9) = _
        rw [Fin.snoc_last]
        exact gval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (2+1) (Eight.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev enc zG :: ev enc zG :: ev enc zH :: ((t₂.map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,hH]
        unfold enc
        rw [mapLift,mapLift]
        exact ((h2.cons _).cons _).cons _
      obtain ⟨K,Q,he,ho,hq⟩ := oneShare enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have no1 : ∀ i : Fin 8, (Fin.last 8 : Fin 9) ≠ i.castSucc := fun i => Ne.symm (Fin.castSucc_ne_last i)
      have no2 : ∀ i : Fin 8, (Fin.last 9 : Fin 10) ≠ i.castSucc.castSucc :=
        fun i => Ne.symm (Fin.castSucc_ne_last i.castSucc)
      have no3 : ∀ i : Fin 8, (Fin.last 8).castSucc ≠ (i.castSucc.castSucc : Fin 10) :=
        fun i h => no1 i (Fin.castSucc_inj.mp h)
      have non : (Fin.last 9 : Fin 10) ≠ (Fin.last 8).castSucc := by decide
      refine ⟨H,G,K,Q,he,?_,?_,?_,hq⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have u := ho i.castSucc.castSucc
        simp only [ts',zH,zG,leaf,consOcc,formOcc,occLift,(no2 i),(no3 i),Nat.zero_add,↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,(no1 i),↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc Q i.castSucc.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 8).castSucc
        simp only [ts',zH,zG,leaf,consOcc,formOcc,non,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last 8) = 1 := by simp only [G,leaf,formOcc,ite_true]
        change formOcc G (Fin.last 8) + formOcc K (Fin.last 8).castSucc +
          formOcc Q (Fin.last 8).castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 9)
        simp only [ts',zH,zG,leaf,consOcc,formOcc,(Ne.symm non),occLiftLast,
          Nat.add_zero,↓reduceIte] at u
        change formOcc K (Fin.last 9) + formOcc Q (Fin.last 9).castSucc ≤ 2
        omega
    · -- H read four times: G a copy of H, K a copy of G
      let G : Formula 9 := leaf (Fin.last 8)
      let K : Formula 10 := leaf (Fin.last 9)
      let zH : Formula 11 := leaf (Fin.last 8).castSucc.castSucc
      let zG : Formula 11 := leaf (Fin.last 9).castSucc
      let zK : Formula 11 := leaf (Fin.last 10)
      let ts' := zK :: zK :: zG :: zH :: ((t₂.map lift).map lift).map lift
      let enc := extended (extended (extended id H) G) K
      have gval (x : Fin 8 → Bool) : formEval G (extended id H x) = formEval H x := by
        change (Fin.snoc x (formEval H x) : Fin 9 → Bool) (Fin.last 8) = _
        rw [Fin.snoc_last]
      have kval (x : Fin 8 → Bool) : formEval K (extended (extended id H) G x) = formEval H x := by
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 10 → Bool) (Fin.last 9) = _
        rw [Fin.snoc_last]
        exact gval x
      have ezh : ev enc zH = formEval H := by
        funext x
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 11 → Bool) (Fin.last 8).castSucc.castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 10 → Bool)
          (Fin.last 8).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc x (formEval H x) : Fin 9 → Bool) (Fin.last 8) = _
        rw [Fin.snoc_last]
      have ezg : ev enc zG = formEval H := by
        funext x
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 11 → Bool) (Fin.last 9).castSucc = _
        rw [Fin.snoc_castSucc]
        change (Fin.snoc (extended id H x) (ev (extended id H) G x) : Fin 10 → Bool) (Fin.last 9) = _
        rw [Fin.snoc_last]
        exact gval x
      have ezk : ev enc zK = formEval H := by
        funext x
        change (Fin.snoc (extended (extended id H) G x) (ev (extended (extended id H) G) K x) :
          Fin 11 → Bool) (Fin.last 10) = _
        rw [Fin.snoc_last]
        exact kval x
      have hm' : (ts'.map (ev enc)).Perm
          (List.replicate (3+1) (Eight.gF k (formEval ta) (formEval tb)) ++ r) := by
        change (ev enc zK :: ev enc zK :: ev enc zG :: ev enc zH ::
          (((t₂.map lift).map lift).map lift).map (ev enc)).Perm _
        rw [ezh,ezg,ezk,hH]
        unfold enc
        rw [mapLift,mapLift,mapLift]
        exact (((h2.cons _).cons _).cons _).cons _
      obtain ⟨Q,he,ho⟩ := plain enc hr ts' hm' (by
        simp only [List.length_append,List.length_replicate]; omega)
      have n1 : (Fin.last 10 : Fin 11) ≠ (Fin.last 8).castSucc.castSucc := by decide
      have n2 : (Fin.last 10 : Fin 11) ≠ (Fin.last 9).castSucc := by decide
      have n3 : (Fin.last 9).castSucc ≠ ((Fin.last 8).castSucc.castSucc : Fin 11) := by decide
      have n4 : (Fin.last 9 : Fin 10) ≠ (Fin.last 8).castSucc := by decide
      refine ⟨H,G,K,Q,he,?_,?_,?_,?_⟩
      · intro i
        rw [combineOcc hp1 hp2 k i,consOcc]
        have no1 : (Fin.last 8 : Fin 9) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
        have no2 : (Fin.last 9 : Fin 10) ≠ i.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no3 : (Fin.last 10 : Fin 11) ≠ i.castSucc.castSucc.castSucc := Ne.symm (Fin.castSucc_ne_last _)
        have no4 : (Fin.last 9).castSucc ≠ (i.castSucc.castSucc.castSucc : Fin 11) :=
          fun h => no2 (Fin.castSucc_inj.mp h)
        have no5 : (Fin.last 8).castSucc.castSucc ≠ (i.castSucc.castSucc.castSucc : Fin 11) :=
          fun h => no1 (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
        have u := ho i.castSucc.castSucc.castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,occLift,no3,no4,no5,
          Nat.zero_add,↓reduceIte] at u
        have g0 : formOcc G i.castSucc = 0 := by simp only [G,leaf,formOcc,no1,↓reduceIte]
        have k0 : formOcc K i.castSucc.castSucc = 0 := by simp only [K,leaf,formOcc,no2,↓reduceIte]
        change formOcc H i + formOcc G i.castSucc + formOcc K i.castSucc.castSucc +
          formOcc Q i.castSucc.castSucc.castSucc = formOcc H i + occ t₂ i
        omega
      · have u := ho (Fin.last 8).castSucc.castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,n1,n3,occLift,occLiftLast,
          Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have g1 : formOcc G (Fin.last 8) = 1 := by simp only [G,leaf,formOcc,ite_true]
        have k1 : formOcc K (Fin.last 8).castSucc = 0 := by simp only [K,leaf,formOcc,n4,↓reduceIte]
        change formOcc G (Fin.last 8) + formOcc K (Fin.last 8).castSucc +
          formOcc Q (Fin.last 8).castSucc.castSucc ≤ 2
        omega
      · have u := ho (Fin.last 9).castSucc
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,n2,(Ne.symm n3),occLift,
          occLiftLast,Nat.zero_add,Nat.add_zero,↓reduceIte] at u
        have k1 : formOcc K (Fin.last 9) = 1 := by simp only [K,leaf,formOcc,ite_true]
        change formOcc K (Fin.last 9) + formOcc Q (Fin.last 9).castSucc ≤ 2
        omega
      · have u := ho (Fin.last 10)
        simp only [ts',zH,zG,zK,leaf,consOcc,formOcc,(Ne.symm n1),(Ne.symm n2),
          occLiftLast,Nat.add_zero,↓reduceIte] at u
        change formOcc Q (Fin.last 10) ≤ 2
        omega
theorem inputOcc (idx : List (Fin 8)) (i : Fin 8) : occ (idx.map leaf) i = idx.count i := by
  induction idx with
  | nil => rfl
  | cons j js ih => simp [consOcc,leaf,formOcc,List.count_cons,ih]; split_ifs <;> omega
theorem extract3 {ys : List Fn} {s} {idx : List (Fin 8)} (h : GateRun ys s (idx.map Eight.var))
    (hc : s + ys.length ≤ idx.length + 3) (hi : ∀ i, idx.count i ≤ 2) :
    ∃ (H : Formula 8) (G : Formula 9) (K : Formula 10) (Q : Formula 11),
      (∀ x, formEval Q (inQ H G K x) = ys.any (fun f => f x)) ∧
      (∀ i, hraw H i + graw G i + kraw K i + qraw Q i ≤ 2) ∧
      gh G + kh K + qh Q ≤ 2 ∧ kg K + qg Q ≤ 2 ∧ qk Q ≤ 2 := by
  have hm : ((idx.map leaf).map formEval).Perm (idx.map Eight.var) := by
    rw [List.map_map]; exact List.Perm.refl _
  obtain ⟨H,G,K,Q,he,ho,hg,hk,hq⟩ := extractForest3 h (idx.map leaf) hm (by simpa using hc)
  exact ⟨H,G,K,Q,he,fun i => (ho i).le.trans ((inputOcc idx i) ▸ hi i),hg,hk,hq⟩
end Extract


/-! ## Eight inputs: single-use elimination, read-twice bound, induction -/
namespace Eight
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev MR (ys : List BF) (s : ℕ) (ws : List BF) : Prop := TR gF (fun k _ _ => MonoA k) ys s ws
def outF (ys : List BF) : BF := fun x => ys.any fun y => y x
def otop (x : Fin 8) : BF := fun p => decide (∃ i, i ≠ x ∧ p i = true)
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
theorem outF_true (ys : List BF) (p : Fin 8 → Bool) :
    outF ys p = true ↔ ∃ y ∈ ys, y p = true := by
  simp [outF]
theorem outF_congr (ys : List BF) (p p' : Fin 8 → Bool) (h : ∀ y ∈ ys, y p = y p') :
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
def XI (x : Fin 8) (w : BF) : Prop := ∀ p b, w (Function.update p x b) = w p
def MonoF (w : BF) : Prop :=
  ∀ p q : Fin 8 → Bool, (∀ i, p i = true → q i = true) → w p = true → w q = true
def InvX (x : Fin 8) (w : BF) : Prop := XI x w ∧ MonoF w ∧ w (fun _ => false) = false
theorem InvX_gate {x : Fin 8} {k : Fin 4} (hk : MonoA k) {a b : BF} (ha : InvX x a)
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
theorem InvX_var {x m : Fin 8} (h : m ≠ x) : InvX x (var m) :=
  ⟨fun p v => by simp [var, Function.update_of_ne h], fun p q hpq hp => hpq m hp, rfl⟩
theorem mono_comm {k : Fin 4} (hk : MonoA k) (a b : BF) : gF k a b = gF k b a := by
  rcases mono_cases k hk with rfl | rfl
  · rw [gF_and, gF_and]; funext p; exact Bool.and_comm _ _
  · rw [gF_or, gF_or]; funext p; exact Bool.or_comm _ _
theorem upd_single_true (i x : Fin 8) :
    Function.update (singleInput i) x true = pairInput i x := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [pairInput]
  · simp [singleInput, pairInput, hm]
theorem single_eq_upd (x : Fin 8) :
    singleInput x = Function.update (fun _ => false) x true := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [singleInput]
  · simp [singleInput, hm]
theorem outF_rel (b' : BF) (p : Fin 8 → Bool) (hb : b' p = false) :
    ∀ (ys ys' : List BF), List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q) ys ys' →
      outF ys p = outF ys' p
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by
    have ih := outF_rel b' p hb _ _ t
    simp only [outF, List.any_cons] at ih ⊢
    rw [h p hb, ih]
def SUc (x : Fin 8) (y0 : BF) (yt : List BF) (s : ℕ) (r : List BF) : Prop :=
  ((if otop x ∈ r then 2 else 3) ≤ s + yt.length ∧
    ∀ S : BF → Prop, (∀ w ∈ r, S w) → S (otop x) →
      UC gF MonoA (s + yt.length - (if otop x ∈ r then 2 else 3)) S
        (rst x (outF (y0 :: yt)))) ∨
  ∃ (c : ℕ) (h0 : BF) (ys' : List BF) (s' : ℕ), s = s' + 1 ∧ ys'.length = yt.length + 1 ∧
    ThrL (fun _ => True) (outF (h0 :: ys')) ∧
    MR (h0 :: ys') s' (List.replicate (c + 1) (var x) ++ r)
theorem SU (x : Fin 8) (y0 : BF) (yt : List BF)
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
    ∃ idx : List (Fin 8), ws = idx.map var
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨i, rfl⟩ := h w (by simp)
    obtain ⟨idx, rfl⟩ := vars_list ws fun w hw => h w (by simp [hw])
    exact ⟨i :: idx, rfl⟩
theorem len_counts : ∀ (idx : List (Fin 8)),
    idx.length = idx.count 0 + idx.count 1 + idx.count 2 + idx.count 3 + idx.count 4 +
      idx.count 5 + idx.count 6 + idx.count 7
  | [] => rfl
  | j :: idx => by
    have ih := len_counts idx
    fin_cases j <;> simp <;> omega
theorem restrict_thr (p : Fin 8) (F : BF) (ht : ThrL (fun _ => True) F) :
    Seven.ThrL (fun _ => True) (proj p (rst p F)) := by
  have single : ∀ (p : Fin 8) (j : Fin 7),
      Function.update (p.insertNth false (singleInput j)) p false = singleInput (p.succAbove j) := by
    decide +kernel
  have pair : ∀ (p : Fin 8) (j k : Fin 7),
      Function.update (p.insertNth false (pairInput j k)) p false =
        pairInput (p.succAbove j) (p.succAbove k) := by
    decide +kernel
  refine ⟨fun j _ => ?_, fun j k _ _ hjk => ?_⟩
  · simpa only [proj,rst,single] using ht.1 (p.succAbove j) trivial
  · simpa only [proj,rst,pair] using ht.2 (p.succAbove j) (p.succAbove k)
      trivial trivial (fun eq => hjk (Fin.succAbove_right_injective eq))
/-- Setting one input to 0 leaves a 7-input function right on weights <= 2: at least 16 gates. -/
theorem sevenLower (p : Fin 8) (F : BF) (ht : ThrL (fun _ => True) F) {k : Nat}
    (h : UC gF MonoA k (fun w => ∃ j, w = var (p.succAbove j)) (rst p F)) : 16 ≤ k := by
  have mapped := UC_map (G' := Seven.gF) (proj p) (fun _ _ _ => rfl)
    _ _ (fun w => ∃ i, w = Seven.var i) _
    (by rintro w ⟨i, rfl⟩; exact ⟨i, projVar p i⟩) h
  by_contra he
  exact Base.M7 (restrict_thr p F ht) (UC_le (by omega) mapped)
theorem count_le_dead (p : Fin 8) : ∀ idx : List (Fin 8), idx.count p ≤ dcount p (idx.map var)
  | [] => by simp [dcount]
  | j::js => by
    have ih := count_le_dead p js
    by_cases e : j=p
    · subst j
      simp [dcount_cons,rst_var_self,ih]
    · simp [e, dcount_cons]
      split <;> omega
/-- In an 18-gate circuit every input is read at most twice (18 - 16 = 2). -/
theorem atMostTwo (y : BF) (ys : List BF) (idx : List (Fin 8)) (s : Nat)
    (h : MR (y::ys) s (idx.map var)) (hsize : s+ys.length=18)
    (thr : ThrL (fun _ => True) (outF (y::ys))) (p : Fin 8) :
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
  have bound := sevenLower p _ thr hh
  have := count_le_dead p idx
  omega
/-- The read-twice case: 16 leaf reads and 19 = 16 + 3, so three excess shared reads. -/
def ImpossibleShared : Prop := ∀ (y : BF) (ys : List BF) (s : Nat) (idx : List (Fin 8)),
  MR (y::ys) s (idx.map var) → s+(y::ys).length ≤ idx.length+3 → (∀ i, idx.count i ≤ 2) →
  ThrL (fun _ => True) (outF (y::ys)) → False
theorem GS7 (one : ImpossibleShared) : ∀ (s : ℕ) (y0 : BF) (yt : List BF) (ws : List BF),
    MR (y0 :: yt) s ws → (∀ w ∈ ws, ∃ i, w = var i) → s + yt.length = 18 →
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
        have hb := sevenLower x _ hF h7
        omega
      · refine ih s' (by omega) h0 ys' _ hrun ?_ (by omega) hthr
        intro w hw'
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact ⟨x, List.eq_of_mem_replicate hw'⟩
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hw'
          exact ⟨m, rfl⟩
theorem mono_nineteen (one : ImpossibleShared) (s : Nat)
    (h : UC gF MonoA s (fun w => ∃ i, w = var i) target) : 19 ≤ s := by
  obtain ⟨u,hu,ws,hw,hr⟩ := to_run targetThr h
  have h18 := transfer 16 (A := MonoA) (fun f hf k hk => by
    by_contra he
    exact Base.M7 hf (UC_le (by omega) hk)) hr hw
  by_contra he
  have eq : u=18 := by omega
  have ee : outF [target] = target := by funext x; simp [outF]
  exact GS7 one u target [] ws hr hw (by simp [eq]) (by rw [ee]; exact targetThr)
theorem sharedImpossible : ImpossibleShared := by
  intro y ys s idx run small count thr
  obtain ⟨H,G,K,Q,he,cost,hH,hG,hK⟩ := Extract.extract3 run small count
  apply Pack.threeShare H G K Q cost hH hG hK
  · intro i
    rw [he]
    exact thr.1 i trivial
  · intro i j hn
    rw [he]
    exact thr.2 i j trivial trivial hn
theorem monotoneLowerBound {s : ℕ} (h : UC gF MonoA s (fun w => ∃ i, w = var i) target) : 19 ≤ s :=
  mono_nineteen sharedImpossible s h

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
    (spec : ∀ x : Fin 8→Bool, C.eval (List.ofFn x) = target x) : 19 ≤ C.size := by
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
end Eight

/-! ## Crown (copied from CrownComposed lines 33-133: monotone circuits, weight-2 promise) -/
namespace Crown
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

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

def pairPt {n : ℕ} (u v : Fin n) : Fin n → Bool := fun i => decide (i = u ∨ i = v)

theorem pairPt_count {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (List.ofFn (pairPt u v)).count true = 2 := by
  rw [List.count_ofFn]
  convert Finset.card_pair huv using 2
  ext i
  simp [pairPt]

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
end Crown

/-! ## Main results -/
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- Monotone fan-in-2 circuits for "at least 2 of 8" need 19 gates. -/
theorem circuitEightLower (C : PEqualNP.CircuitLowerBounds.Circuit) (ok : PEqualNP.MetaComplexity.Monotone2 C)
    (spec : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) :
    19 ≤ C.size :=
  Eight.circuitLower C ok spec

/-- crown_8 >= 27: L-meta-18508 turns a crown representation with s gates into a monotone circuit
with at most s - 8 gates that is right on weights <= 2, hence on all inputs (`th2_extend`). -/
theorem crown8_ge27 : ∀ s : ℕ,
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) s → 27 ≤ s := by
  intro s h
  obtain ⟨C, hC, hsize, hpos, hneg⟩ := PEqualNP.Outside.L_meta_18508 8 s (by norm_num) h
  have := circuitEightLower C hC (Crown.th2_extend C hC hpos hneg)
  omega

theorem crown8_lower : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) 26 :=
  fun h => absurd (crown8_ge27 26 h) (by norm_num)

/-- crown_8 <= 27: L-meta-18183 at r = 2, c = 4 (3·8 + 2·6 − 9 = 27). -/
theorem crown8_upper : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) 27 :=
  PEqualNP.Outside.L_meta_18183 2 4 (by norm_num) (by norm_num)

theorem repSize_crown8 : PEqualNP.Represents.repSize (fun u v : Fin 8 => decide (u ≠ v)) = 27 := by
  unfold PEqualNP.Represents.repSize
  apply le_antisymm
  · exact sInf_le ⟨27, by norm_num, crown8_upper⟩
  · apply le_sInf
    rintro b ⟨k, rfl, hk⟩
    exact_mod_cast crown8_ge27 k hk

end PNPFork.ThresholdEight

#print axioms PNPFork.ThresholdEight.circuitEightLower
#print axioms PNPFork.ThresholdEight.crown8_ge27
#print axioms PNPFork.ThresholdEight.crown8_lower
#print axioms PNPFork.ThresholdEight.crown8_upper
#print axioms PNPFork.ThresholdEight.repSize_crown8
