import Mathlib.Tactic
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_12408

/-!
# OR-only encoders of 16 one-hot inputs need at least 22 gates

From an OR-only fan-in-two circuit with at most 21 gates that has, for each of the four bits,
a wire equal to that bit of the index on the 16 one-hot inputs, two gates are erased (each is a
copy of an earlier wire, or constantly false, on rows 1..14) and the inputs 0 and 15 are
dropped. The result is a circuit on 14 inputs with at most 19 gates computing the bits of
`p + 1`, which `PEqualNP.Outside.L_meta_12408` rules out.
-/

namespace PNPFork.OrOnly22

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves

/-! ## Evaluation helpers, copied from `PEqualNP/Outside/L_meta_17539.lean` -/

/-- One evaluation step: append the value of gate `g` to the wire list `w`.
(Copied from `PEqualNP/Outside/L_meta_17539.lean`.) -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem fold_prefix : ∀ (gs : List Gate) (w : List Bool),
    ∃ t, gs.foldl step w = w ++ t ∧ t.length = gs.length
  | [], w => ⟨[], by simp⟩
  | g :: gs, w => by
    obtain ⟨t, ht, hl⟩ := fold_prefix gs (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]
    simp [step]

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix gs w
  rw [ht, List.length_append, hl]

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem fold_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, -⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ hi]

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false :=
  List.getD_eq_default _ _ hi

/-- Where wire `i` of the erased circuit sits in the old one (`k = n + m`).
(Copied from `PEqualNP/Outside/L_meta_17539.lean`.) -/
def up (k i : ℕ) : ℕ := if i < k then i else i + 1

/-- The renamed copy of a gate after the erased one.
(Copied from `PEqualNP/Outside/L_meta_17539.lean`.) -/
def ren (n m p : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (eraseRedirect n m p)⟩

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem up_redir (n m p r : ℕ) (hr : r ≠ n + m) : up (n + m) (eraseRedirect n m p r) = r := by
  unfold up eraseRedirect
  split_ifs <;> omega

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem sim (n m p : ℕ) : ∀ (rest : List Gate) (U V : List Bool),
    (∀ i, U.getD i false = V.getD (up (n + m) i) false) → n + m ≤ U.length →
    V.length = U.length + 1 →
    ((U.getD p false = V.getD (n + m) false ∧ (p < n + m ∨ U.length + rest.length < p)) ∨
      ∀ g ∈ rest, n + m ∉ g.inputs) →
    ∀ i, ((rest.map (ren n m p)).foldl step U).getD i false =
      (rest.foldl step V).getD (up (n + m) i) false
  | [], U, V, hrel, _, _, _ => by simpa using hrel
  | g :: rest, U, V, hrel, hk, hlen, hS => by
    have hread : ∀ r ∈ g.inputs, U.getD (eraseRedirect n m p r) false = V.getD r false := by
      intro r hr
      by_cases hrk : r = n + m
      · subst hrk
        rcases hS with ⟨hS, -⟩ | hS
        · simpa [eraseRedirect] using hS
        · exact absurd hr (hS g (List.mem_cons_self ..))
      · rw [hrel, up_redir n m p r hrk]
    set a := g.op.eval (g.inputs.map fun i => V.getD i false) with ha
    have hU : step U (ren n m p g) = U ++ [a] := by
      simp only [step, ren, List.map_map]
      congr 3
      exact List.map_congr_left fun r hr => hread r hr
    have hV : step V g = V ++ [a] := rfl
    simp only [List.map_cons, List.foldl_cons, hU, hV]
    apply sim n m p rest
    · intro i
      rcases lt_trichotomy i U.length with hi | rfl | hi
      · have hup : up (n + m) i < V.length := by unfold up; split_ifs <;> omega
        rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hup, hrel]
      · have hup : up (n + m) U.length = V.length := by unfold up; split_ifs <;> omega
        rw [hup, List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ le_rfl]
        simp
      · rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by simp; unfold up; split_ifs <;> omega)]
    · simp; omega
    · simp; omega
    · rcases hS with ⟨hS, hp⟩ | hS
      · left
        refine ⟨?_, ?_⟩
        · rw [List.getD_append _ _ _ _ (by omega : n + m < V.length)]
          rcases hp with hp | hp
          · rw [List.getD_append _ _ _ _ (by omega)]; exact hS
          · rw [getD_ge _ _ (by simp at hp ⊢; omega)]
            rw [getD_ge _ _ (by simp at hp ⊢; omega)] at hS
            exact hS
        · rcases hp with hp | hp
          · exact Or.inl hp
          · right; simp at hp ⊢; omega
      · exact Or.inr fun g' hg' => hS g' (List.mem_cons_of_mem _ hg')

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem erase_gates (n : ℕ) (C : Circuit) (m p : ℕ) (hm : m < C.gates.length) :
    (eraseGate n C m p).gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (ren n m p) ∧
    (eraseGate n C m p).output = eraseRedirect n m p C.output := by
  unfold eraseGate
  rw [ite_eq_left hm]
  exact ⟨rfl, rfl⟩

-- Copied from `PEqualNP/Outside/L_meta_17539.lean`.
theorem erase_size (n : ℕ) (C : Circuit) (m p : ℕ) (hm : m < C.gates.length) :
    (eraseGate n C m p).size + 1 = C.size := by
  unfold Circuit.size
  rw [(erase_gates n C m p hm).1]
  simp
  omega

/-! ## Wire values -/

theorem step_length (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem len_snoc (l : List Bool) (a : Bool) : (l ++ [a]).length = l.length + 1 := by simp

theorem mem_of_get (l : List Gate) (j : ℕ) (g : Gate) (h : l[j]? = some g) : g ∈ l :=
  List.mem_of_getElem? h

theorem lt_of_get (l : List Gate) (j : ℕ) (g : Gate) (h : l[j]? = some g) : j < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem wire_length (C : Circuit) (y : List Bool) :
    (C.wires y).length = y.length + C.gates.length := by
  rw [wires_eq, fold_length]

theorem wire_input (C : Circuit) (y : List Bool) (i : ℕ) (hi : i < y.length) :
    (C.wires y).getD i false = y.getD i false := by
  rw [wires_eq]; exact fold_getD_lt _ _ _ hi

theorem wire_ge (C : Circuit) (y : List Bool) (i : ℕ) (hi : y.length + C.gates.length ≤ i) :
    (C.wires y).getD i false = false :=
  getD_ge _ _ (by rw [wire_length]; exact hi)

/-- The value of gate `j`: its operation on the wires it reads, a read of a wire that does not
exist yet giving `false`. -/
theorem wire_gate (C : Circuit) (y : List Bool) (n j : ℕ) (g : Gate) (hy : y.length = n)
    (hg : C.gates[j]? = some g) :
    (C.wires y).getD (n + j) false =
      g.op.eval (g.inputs.map fun i => if i < n + j then (C.wires y).getD i false else false) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  set A := (C.gates.take j).foldl step y with hAdef
  have hAl : A.length = n + j := by
    rw [hAdef, fold_length, hy, List.length_take]; omega
  have hW : C.wires y = (C.gates.drop (j + 1)).foldl step (step A C.gates[j]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hA : ∀ i, A.getD i false = if i < n + j then (C.wires y).getD i false else false := by
    intro i
    split_ifs with hi
    · rw [hW, fold_getD_lt (C.gates.drop (j + 1)) _ i (by rw [step_length]; omega), step,
        List.getD_append _ _ _ _ (by omega)]
    · exact getD_ge _ _ (by omega)
  have hlhs : (C.wires y).getD (n + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => A.getD i false) := by
    rw [hW, fold_getD_lt (C.gates.drop (j + 1)) _ (n + j) (by rw [step_length]; omega), step,
      List.getD_append_right _ _ _ _ (by omega)]
    simp [hAl]
  rw [hlhs]
  simp only [hA]

/-- An OR gate is true exactly when one of the existing wires it reads is true. -/
theorem wire_or (C : Circuit) (y : List Bool) (n j : ℕ) (g : Gate) (hy : y.length = n)
    (hg : C.gates[j]? = some g) (ho : g.op = GateOp.or) :
    (C.wires y).getD (n + j) false = true ↔
      ∃ i ∈ g.inputs, i < n + j ∧ (C.wires y).getD i false = true := by
  rw [wire_gate C y n j g hy hg, ho]
  show (g.inputs.map _).any id = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hbt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    by_cases hlt : i < n + j
    · rw [ite_eq_left hlt] at hbt; exact ⟨i, hi, hlt, hbt⟩
    · rw [ite_eq_right hlt] at hbt; exact absurd hbt (by simp)
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, by rw [ite_eq_left hlt]; exact h⟩

theorem wire_cases (C : Circuit) (n w : ℕ) :
    w < n ∨ (∃ j g, w = n + j ∧ C.gates[j]? = some g) ∨ n + C.gates.length ≤ w := by
  by_cases h1 : w < n
  · exact Or.inl h1
  · by_cases h2 : w < n + C.gates.length
    · refine Or.inr (Or.inl ⟨w - n, C.gates[w - n]'(by omega), by omega, ?_⟩)
      exact List.getElem?_eq_getElem (by omega)
    · exact Or.inr (Or.inr (by omega))

/-! ## One-hot inputs -/

/-- The one-hot input of length `N` with a `true` at position `p`. -/
def onehot (N : ℕ) (p : Fin N) : List Bool := List.ofFn fun q : Fin N => decide (q = p)

theorem onehot_length (N : ℕ) (p : Fin N) : (onehot N p).length = N := by simp [onehot]

theorem onehot_getD (N : ℕ) (p : Fin N) (i : ℕ) :
    (onehot N p).getD i false = decide (i = p.val) := by
  unfold onehot
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have := p.isLt
  by_cases hi : i < N
  · simp [hi, Fin.ext_iff]
  · simp [hi]; omega

/-! ## Erasing a gate, wire by wire (adapted from `erase_eval` of L_meta_17539) -/

/-- Wire `i` of the erased circuit is wire `up (n + m) i` of the old one, on every input where
the erased gate equals its redirect target. -/
theorem erase_up (n : ℕ) (C : Circuit) (m p : ℕ) (y : List Bool) (hy : y.length = n)
    (hm : m < C.gates.length) (hp : p < n + m ∨ n + C.gates.length ≤ p)
    (hc : (C.wires y).getD (n + m) false = (C.wires y).getD p false) :
    ∀ i, ((eraseGate n C m p).wires y).getD i false = (C.wires y).getD (up (n + m) i) false := by
  obtain ⟨hg, -⟩ := erase_gates n C m p hm
  have hsplit : C.gates = C.gates.take m ++ C.gates[m] :: C.gates.drop (m + 1) := by
    rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
  set A := (C.gates.take m).foldl step y with hA
  have hAl : A.length = n + m := by
    rw [hA, fold_length, hy, List.length_take]; omega
  set rest := C.gates.drop (m + 1) with hrest
  have hrl : rest.length = C.gates.length - (m + 1) := List.length_drop
  have hW : C.wires y = rest.foldl step (step A C.gates[m]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hW' : (eraseGate n C m p).wires y = (rest.map (ren n m p)).foldl step A := by
    rw [wires_eq, hg, List.foldl_append]
  have hVl : (step A C.gates[m]).length = A.length + 1 := by simp [step]
  have hWl : (C.wires y).length = n + C.gates.length := by
    rw [wires_eq, fold_length, hy]
  have hstable : ∀ i, i < n + m + 1 →
      (step A C.gates[m]).getD i false = (C.wires y).getD i false := by
    intro i hi
    rw [hW, fold_getD_lt _ _ _ (by omega)]
  have hsim := sim n m p rest A (step A C.gates[m]) (by
      intro i
      by_cases hi : i < n + m
      · simp only [up, ite_eq_left hi, step]
        rw [List.getD_append _ _ _ _ (by omega)]
      · simp only [up, ite_eq_right hi]
        rw [getD_ge _ _ (by omega), getD_ge _ _ (by omega)])
    (by omega) hVl (by
      left
      refine ⟨?_, ?_⟩
      · rw [hstable _ (by omega)]
        rcases hp with hp | hp
        · rw [hc, ← hstable _ (by omega), step, List.getD_append _ _ _ _ (by omega)]
        · rw [getD_ge _ _ (by omega), hc, getD_ge _ _ (by omega)]
      · rcases hp with hp | hp
        · exact Or.inl hp
        · right; omega)
  intro i
  rw [hW', hsim, ← hW]

/-- Every wire `x` of the old circuit survives in the erased circuit at `eraseRedirect n m p x`,
on every input where the erased gate equals its redirect target. -/
theorem erase_wire (n : ℕ) (C : Circuit) (m p : ℕ) (y : List Bool) (hy : y.length = n)
    (hm : m < C.gates.length) (hp : p < n + m ∨ n + C.gates.length ≤ p)
    (hc : (C.wires y).getD (n + m) false = (C.wires y).getD p false) (x : ℕ) :
    ((eraseGate n C m p).wires y).getD (eraseRedirect n m p x) false =
      (C.wires y).getD x false := by
  rw [erase_up n C m p y hy hm hp hc]
  by_cases hx : x = n + m
  · subst hx
    have hr : eraseRedirect n m p (n + m) = p := by unfold eraseRedirect; simp
    rw [hr, hc]
    rcases hp with hp | hp
    · have hu : up (n + m) p = p := by unfold up; rw [ite_eq_left hp]
      rw [hu]
    · have hu : up (n + m) p = p + 1 := by unfold up; rw [ite_eq_right (by omega)]
      rw [hu, wire_ge C y (p + 1) (by omega), wire_ge C y p (by omega)]
  · rw [up_redir n m p x hx]

theorem erase_ok (n : ℕ) (C : Circuit) (m p : ℕ)
    (hC : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (eraseGate n C m p).gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
  intro g hg
  unfold eraseGate at hg
  split_ifs at hg with hm
  · rcases List.mem_append.mp hg with h | h
    · exact hC g (List.mem_of_mem_take h)
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
      have := hC g' (List.mem_of_mem_drop hg')
      simpa using this
  · exact hC g hg

theorem erase_len (n : ℕ) (C : Circuit) (m p : ℕ) (hm : m < C.gates.length) :
    (eraseGate n C m p).gates.length = C.gates.length - 1 := by
  have := erase_size n C m p hm
  unfold Circuit.size at this
  omega

/-! ## Dropping inputs 0 and 15 -/

/-- The new index of old wire `i`: inputs `1..14` move down by one, inputs `0` and `15` go to a
wire that never exists, gates move down by two. -/
def rho (i : ℕ) : ℕ := if i = 0 ∨ i = 15 then 1000 else if i < 16 then i - 1 else i - 2

/-- The circuit on 14 inputs: every read renamed by `rho`. -/
def reindex (C : Circuit) : Circuit :=
  { gates := C.gates.map fun g => ⟨g.op, g.inputs.map rho⟩, output := rho C.output }

theorem reindex_sim : ∀ (rest : List Gate) (U W : List Bool), U.length + 2 = W.length →
    16 ≤ W.length → U.length + rest.length ≤ 1000 →
    (∀ i, U.getD (rho i) false = W.getD i false) →
    ∀ i, ((rest.map fun g => (⟨g.op, g.inputs.map rho⟩ : Gate)).foldl step U).getD (rho i) false =
      (rest.foldl step W).getD i false
  | [], U, W, _, _, _, hrel => by simpa using hrel
  | g :: rest, U, W, hl, h16, hb, hrel => by
    set a := g.op.eval (g.inputs.map fun i => W.getD i false) with ha
    have hU : step U ⟨g.op, g.inputs.map rho⟩ = U ++ [a] := by
      simp only [step, List.map_map]
      congr 3
      exact List.map_congr_left fun r _ => hrel r
    have hV : step W g = W ++ [a] := rfl
    simp only [List.map_cons, List.foldl_cons, hU, hV]
    simp only [List.length_cons] at hb
    apply reindex_sim rest
    · rw [len_snoc, len_snoc]; omega
    · rw [len_snoc]; omega
    · rw [len_snoc]; omega
    · intro i
      rcases lt_trichotomy i W.length with hi | rfl | hi
      · by_cases h0 : i = 0 ∨ i = 15
        · have hr : rho i = 1000 := by unfold rho; rw [ite_eq_left h0]
          rw [hr, getD_ge (U ++ [a]) 1000 (by rw [len_snoc]; omega),
            List.getD_append _ _ _ _ hi, ← hrel i, hr, getD_ge U 1000 (by omega)]
        · have hr : rho i < U.length := by unfold rho; rw [ite_eq_right h0]; split_ifs <;> omega
          rw [List.getD_append _ _ _ _ hr, List.getD_append _ _ _ _ hi, hrel]
      · have hr : rho W.length = U.length := by unfold rho; split_ifs <;> omega
        rw [hr, List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ le_rfl]
        simp
      · have hr : rho i = i - 2 := by unfold rho; split_ifs <;> omega
        rw [hr, getD_ge (U ++ [a]) (i - 2) (by rw [len_snoc]; omega),
          getD_ge (W ++ [a]) i (by rw [len_snoc]; omega)]

theorem reindex_wires (C : Circuit) (y y' : List Bool) (hy : y.length = 16)
    (hy' : y'.length = 14) (hC : C.gates.length ≤ 900)
    (hrel : ∀ i, y'.getD (rho i) false = y.getD i false) (i : ℕ) :
    ((reindex C).wires y').getD (rho i) false = (C.wires y).getD i false :=
  reindex_sim C.gates y' y (by omega) (by omega) (by omega) hrel i

theorem onehot_rel (p' : Fin 14) (p : Fin 16) (hp : p.val = p'.val + 1) (i : ℕ) :
    (onehot 14 p').getD (rho i) false = (onehot 16 p).getD i false := by
  rw [onehot_getD, onehot_getD]
  have := p'.isLt
  unfold rho
  split_ifs with h1 h2 <;> simp only [decide_eq_decide] <;> constructor <;> intro <;> omega

/-! ## The two gates to erase -/

/-- A gate of fan-in at most two reading a wire that is false on every input of `Y` equals, on
those inputs, its other input (if that exists yet) or a wire that never exists. -/
theorem copy_gate (C : Circuit) (Y : List Bool → Prop) (n : ℕ) (hY : ∀ y, Y y → y.length = n)
    (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g) (ho : g.op = GateOp.or)
    (hl : g.inputs.length ≤ 2) (z : ℕ) (hz : z ∈ g.inputs)
    (hzf : ∀ y, Y y → (C.wires y).getD z false = false) :
    ∃ q, (q < n + j ∨ n + C.gates.length ≤ q) ∧
      ∀ y, Y y → (C.wires y).getD (n + j) false = (C.wires y).getD q false := by
  have key : ∃ u ∈ g.inputs, ∀ i ∈ g.inputs, i = z ∨ i = u := by
    generalize g.inputs = I at hz hl ⊢
    rcases I with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp at hz
    · simp at hz
      exact ⟨a, by simp, fun i hi => by simp at hi; omega⟩
    · simp at hz
      by_cases hza : z = a
      · exact ⟨b, by simp, fun i hi => by simp at hi; omega⟩
      · exact ⟨a, by simp, fun i hi => by simp at hi; omega⟩
    · simp only [List.length_cons] at hl; omega
  obtain ⟨u, hu, hall⟩ := key
  by_cases hun : u < n + j
  · refine ⟨u, Or.inl hun, fun y hy => ?_⟩
    rw [Bool.eq_iff_iff, wire_or C y n j g (hY y hy) hg ho]
    constructor
    · rintro ⟨i, hi, hlt, hiv⟩
      rcases hall i hi with rfl | rfl
      · rw [hzf y hy] at hiv; exact absurd hiv (by simp)
      · exact hiv
    · intro huv
      exact ⟨u, hu, hun, huv⟩
  · refine ⟨n + C.gates.length, Or.inr le_rfl, fun y hy => ?_⟩
    rw [wire_ge C y (n + C.gates.length) (by have := hY y hy; omega), Bool.eq_false_iff]
    intro htrue
    obtain ⟨i, hi, hlt, hiv⟩ := (wire_or C y n j g (hY y hy) hg ho).mp htrue
    rcases hall i hi with rfl | rfl
    · rw [hzf y hy] at hiv; exact absurd hiv (by simp)
    · exact hun hlt

/-- If a wire other than input 15 is true on row 15, some gate reads input 15. -/
theorem reach15 (C : Circuit) (hC : ∀ g ∈ C.gates, g.op = GateOp.or) :
    ∀ w, w ≠ 15 → (C.wires (onehot 16 15)).getD w false = true →
      ∃ j g, C.gates[j]? = some g ∧ 15 ∈ g.inputs ∧ 16 + j ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    rcases wire_cases C 16 w with hlt | ⟨j, g, rfl, hg⟩ | hge
    · rw [wire_input C _ w (by rw [onehot_length]; exact hlt), onehot_getD] at hv
      simp at hv; omega
    · have hgo := hC g (mem_of_get _ _ _ hg)
      obtain ⟨i, hi, hlt, hiv⟩ := (wire_or C _ 16 j g (onehot_length 16 15) hg hgo).mp hv
      by_cases hi15 : i = 15
      · subst hi15
        exact ⟨j, g, hg, hi, le_refl _⟩
      · obtain ⟨j', g', hg', h15, hle⟩ := ih i hlt hi15 hiv
        exact ⟨j', g', hg', h15, by omega⟩
    · rw [wire_ge C _ w (by rw [onehot_length]; exact hge)] at hv
      exact absurd hv (by simp)

/-- Case of a unique gate `g0` reading input 15: every wire other than 15 that is true on row
15 contains (as a set of rows) gate `g0`, and is `g0` or lies above a later gate reading `g0`. -/
theorem claimB (C : Circuit) (hC : ∀ g ∈ C.gates, g.op = GateOp.or) (g0 : ℕ)
    (huniq : ∀ j g, C.gates[j]? = some g → 15 ∈ g.inputs → j = g0) :
    ∀ w, w ≠ 15 → (C.wires (onehot 16 15)).getD w false = true →
      (∀ p : Fin 16, (C.wires (onehot 16 p)).getD (16 + g0) false = true →
          (C.wires (onehot 16 p)).getD w false = true) ∧
      (w = 16 + g0 ∨
        ∃ h H, C.gates[h]? = some H ∧ g0 < h ∧ 16 + h ≤ w ∧ 16 + g0 ∈ H.inputs) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    rcases wire_cases C 16 w with hlt | ⟨j, g, rfl, hg⟩ | hge
    · rw [wire_input C _ w (by rw [onehot_length]; exact hlt), onehot_getD] at hv
      simp at hv; omega
    · have hgo := hC g (mem_of_get _ _ _ hg)
      obtain ⟨i, hi, hlt, hiv⟩ := (wire_or C _ 16 j g (onehot_length 16 15) hg hgo).mp hv
      by_cases hi15 : i = 15
      · subst hi15
        have hj := huniq j g hg hi
        subst hj
        exact ⟨fun p hp => hp, Or.inl rfl⟩
      · obtain ⟨hsub, hrest⟩ := ih i hlt hi15 hiv
        refine ⟨fun p hp => (wire_or C _ 16 j g (onehot_length 16 p) hg hgo).mpr
          ⟨i, hi, hlt, hsub p hp⟩, Or.inr ?_⟩
        rcases hrest with rfl | ⟨h, H, hH, hgh, hle, hin⟩
        · exact ⟨j, g, hg, by omega, le_refl _, hi⟩
        · exact ⟨h, H, hH, hgh, by omega, hin⟩
    · rw [wire_ge C _ w (by rw [onehot_length]; exact hge)] at hv
      exact absurd hv (by simp)

theorem bits_some : ∀ v : Fin 4, ∃ p : Fin 16, p.val ≠ 15 ∧ Nat.testBit p.val v.val = true := by
  decide

theorem bits_15 : ∀ v : Fin 4, Nat.testBit (15 : Fin 16).val v.val = true := by decide

theorem bits_all : ∀ p : Fin 16, (∀ v : Fin 4, Nat.testBit p.val v.val = true) → p.val = 15 := by
  decide

/-- Two gates `m2 < m1`, each equal on rows 1..14 to a redirect target that is an earlier wire
or a wire that never exists. -/
theorem pair_exists (C : Circuit)
    (hC : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) (w : Fin 4 → ℕ)
    (hw : ∀ v : Fin 4, ∀ p : Fin 16,
      (C.wires (onehot 16 p)).getD (w v) false = Nat.testBit p.val v.val) :
    ∃ m1 m2 p1 p2, m2 < m1 ∧ m1 < C.gates.length ∧
      (p1 < 16 + m1 ∨ 16 + C.gates.length ≤ p1) ∧ (p2 < 16 + m2 ∨ 16 + C.gates.length ≤ p2) ∧
      ∀ p : Fin 16, p.val ≠ 0 → p.val ≠ 15 →
        (C.wires (onehot 16 p)).getD (16 + m1) false = (C.wires (onehot 16 p)).getD p1 false ∧
        (C.wires (onehot 16 p)).getD (16 + m2) false = (C.wires (onehot 16 p)).getD p2 false := by
  have hor : ∀ g ∈ C.gates, g.op = GateOp.or := fun g hg => (hC g hg).1
  let Y : List Bool → Prop := fun y => ∃ p : Fin 16, p.val ≠ 0 ∧ p.val ≠ 15 ∧ y = onehot 16 p
  have hY : ∀ y, Y y → y.length = 16 := by
    rintro y ⟨p, -, -, rfl⟩; exact onehot_length 16 p
  have h15 : ∀ y, Y y → (C.wires y).getD 15 false = false := by
    rintro y ⟨p, hp0, hp15, rfl⟩
    rw [wire_input C _ 15 (by rw [onehot_length]; omega), onehot_getD]
    simp; omega
  have hwne : ∀ v, w v ≠ 15 := by
    intro v hv
    obtain ⟨p, hp15, hpt⟩ := bits_some v
    have := hw v p
    rw [hv, wire_input C _ 15 (by rw [onehot_length]; omega), onehot_getD, hpt] at this
    simp at this; omega
  have hw15 : ∀ v, (C.wires (onehot 16 15)).getD (w v) false = true := by
    intro v; rw [hw]; exact bits_15 v
  obtain ⟨g0, G, hG, hG15, -⟩ := reach15 C hor (w 0) (hwne 0) (hw15 0)
  by_cases hA : ∃ (j1 : ℕ) (g1 : Gate) (j2 : ℕ) (g2 : Gate),
      C.gates[j1]? = some g1 ∧ C.gates[j2]? = some g2 ∧ j1 < j2 ∧
      15 ∈ g1.inputs ∧ 15 ∈ g2.inputs
  · obtain ⟨j1, g1, j2, g2, hg1, hg2, hlt, h1, h2⟩ := hA
    obtain ⟨q1, hq1, hc1⟩ := copy_gate C Y 16 hY j2 g2 hg2 (hor g2 (mem_of_get _ _ _ hg2))
      (hC g2 (mem_of_get _ _ _ hg2)).2 15 h2 h15
    obtain ⟨q2, hq2, hc2⟩ := copy_gate C Y 16 hY j1 g1 hg1 (hor g1 (mem_of_get _ _ _ hg1))
      (hC g1 (mem_of_get _ _ _ hg1)).2 15 h1 h15
    exact ⟨j2, j1, q1, q2, hlt, lt_of_get _ _ _ hg2, hq1, hq2, fun p hp0 hp15 =>
      ⟨hc1 _ ⟨p, hp0, hp15, rfl⟩, hc2 _ ⟨p, hp0, hp15, rfl⟩⟩⟩
  · have huniq : ∀ j g, C.gates[j]? = some g → 15 ∈ g.inputs → j = g0 := by
      intro j g hg h
      rcases lt_trichotomy j g0 with hj | hj | hj
      · exact absurd ⟨j, g, g0, G, hg, hG, hj, h, hG15⟩ hA
      · exact hj
      · exact absurd ⟨g0, G, j, g, hG, hg, hj, hG15, h⟩ hA
    have hB := fun v => claimB C hor g0 huniq (w v) (hwne v) (hw15 v)
    have hg0z : ∀ p : Fin 16, p.val ≠ 0 → p.val ≠ 15 →
        (C.wires (onehot 16 p)).getD (16 + g0) false = false := by
      intro p hp0 hp15
      rw [Bool.eq_false_iff]
      intro ht
      have hall : ∀ v : Fin 4, Nat.testBit p.val v.val = true := fun v => by
        rw [← hw v p]; exact (hB v).1 p ht
      exact hp15 (bits_all p hall)
    obtain ⟨h, H, hH, hgh, -, hin⟩ : ∃ h H, C.gates[h]? = some H ∧ g0 < h ∧ 16 + h ≤ w 0 ∧
        16 + g0 ∈ H.inputs := by
      rcases (hB 0).2 with heq | hex
      · exfalso
        have h1 := hw 0 1
        rw [heq, hg0z 1 (by decide) (by decide)] at h1
        exact absurd h1 (by decide)
      · exact hex
    obtain ⟨q1, hq1, hc1⟩ := copy_gate C Y 16 hY h H hH (hor H (mem_of_get _ _ _ hH))
      (hC H (mem_of_get _ _ _ hH)).2 (16 + g0) hin
      (by rintro y ⟨p, hp0, hp15, rfl⟩; exact hg0z p hp0 hp15)
    refine ⟨h, g0, q1, 16 + C.gates.length, hgh, lt_of_get _ _ _ hH, hq1, Or.inr le_rfl,
      fun p hp0 hp15 => ⟨hc1 _ ⟨p, hp0, hp15, rfl⟩, ?_⟩⟩
    rw [hg0z p hp0 hp15, wire_ge C (onehot 16 p) (16 + C.gates.length)
      (by have := onehot_length 16 p; omega)]

end PNPFork.OrOnly22

open PNPFork.OrOnly22 PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves in
theorem PNPFork.OrOnly22.or_only_encoder16_ge22 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧ C.size ≤ 21 ∧
        ∀ v : Fin 4, ∃ w : ℕ, ∀ p : Fin 16,
          (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = Nat.testBit p.val v.val) := by
  rintro ⟨C, hC, hsize, hw⟩
  choose w hw using hw
  have hw' : ∀ v : Fin 4, ∀ p : Fin 16,
      (C.wires (onehot 16 p)).getD (w v) false = Nat.testBit p.val v.val := hw
  obtain ⟨m1, m2, p1, p2, h21, hm1, hp1, hp2, hc⟩ := pair_exists C hC w hw'
  have hsz : C.gates.length ≤ 21 := hsize
  set C1 := eraseGate 16 C m1 p1 with hC1
  set C2 := eraseGate 16 C1 m2 p2 with hC2
  have hl1 : C1.gates.length = C.gates.length - 1 := erase_len 16 C m1 p1 hm1
  have hm2 : m2 < C1.gates.length := by omega
  have hl2 : C2.gates.length = C1.gates.length - 1 := erase_len 16 C1 m2 p2 hm2
  have hok1 := erase_ok 16 C m1 p1 hC
  have hok2 := erase_ok 16 C1 m2 p2 hok1
  have hrow1 : ∀ p : Fin 16, p.val ≠ 0 → p.val ≠ 15 → ∀ x,
      (C1.wires (onehot 16 p)).getD (eraseRedirect 16 m1 p1 x) false =
        (C.wires (onehot 16 p)).getD x false :=
    fun p hp0 hp15 x =>
      erase_wire 16 C m1 p1 (onehot 16 p) (onehot_length 16 p) hm1 hp1 (hc p hp0 hp15).1 x
  have hrow2 : ∀ p : Fin 16, p.val ≠ 0 → p.val ≠ 15 → ∀ x,
      (C2.wires (onehot 16 p)).getD (eraseRedirect 16 m2 p2 x) false =
        (C1.wires (onehot 16 p)).getD x false := by
    intro p hp0 hp15 x
    apply erase_wire 16 C1 m2 p2 (onehot 16 p) (onehot_length 16 p) hm2 (by omega)
    have e1 : eraseRedirect 16 m1 p1 (16 + m2) = 16 + m2 := by
      unfold eraseRedirect; split_ifs <;> omega
    rw [← e1, hrow1 p hp0 hp15]
    rcases hp2 with hp2 | hp2
    · have e2 : eraseRedirect 16 m1 p1 p2 = p2 := by
        unfold eraseRedirect; split_ifs <;> omega
      rw [← e2, hrow1 p hp0 hp15]
      exact (hc p hp0 hp15).2
    · rw [(hc p hp0 hp15).2, wire_ge C (onehot 16 p) p2 (by have := onehot_length 16 p; omega),
        wire_ge C1 (onehot 16 p) p2 (by have := onehot_length 16 p; omega)]
  refine PEqualNP.Outside.L_meta_12408 ⟨reindex C2, ?_, ?_, fun v =>
    ⟨rho (eraseRedirect 16 m2 p2 (eraseRedirect 16 m1 p1 (w v))), fun p' => ?_⟩⟩
  · intro g hg
    simp only [reindex, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hok2 g' hg'
    simpa using this
  · show (C2.gates.map _).length ≤ 19
    rw [List.length_map]; omega
  · obtain ⟨p, hpv⟩ : ∃ p : Fin 16, p.val = p'.val + 1 := ⟨⟨p'.val + 1, by omega⟩, rfl⟩
    have hp0 : p.val ≠ 0 := by omega
    have hp15 : p.val ≠ 15 := by have := p'.isLt; omega
    show ((reindex C2).wires (onehot 14 p')).getD _ false = _
    rw [reindex_wires C2 (onehot 16 p) (onehot 14 p') (onehot_length 16 p) (onehot_length 14 p')
      (by omega) (onehot_rel p' p hpv), hrow2 p hp0 hp15, hrow1 p hp0 hp15, hw' v p, hpv]

#print axioms PNPFork.OrOnly22.or_only_encoder16_ge22
