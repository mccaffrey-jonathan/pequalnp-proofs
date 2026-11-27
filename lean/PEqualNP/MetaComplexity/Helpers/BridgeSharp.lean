import PEqualNP.MetaComplexity.Helpers.RepReads
import PEqualNP.Outside.L_meta_9020

/-!
# The bridge with a sharp literal block

Helper module. For `A : Fin (2 ^ k) → Fin (2 ^ l) → Bool`, a small circuit for the adjacency
function `adjFun A` (on `k + l` bits) gives a small one-a-side representation of `A`.

Prior work. The project already has the bridge in Lean:

* L-meta-9020: the dual rail, `HasCircuitSize n f s → HasLitSize n f (2 * s)`. It is used here
  as it stands (`bridge_2s`); this module has no dual rail of its own.
* L-meta-9019 (literal form, `s + 3 * 2 ^ k + 3 * 2 ^ l`), L-meta-9021 (circuit form,
  `2 * s + 3 * 2 ^ k + 3 * 2 ^ l`) and L-meta-9022 (its contrapositive): `3 * 2 ^ k` gates a side.
* L-meta-9023: `2 * 2 ^ k + k * 2 ^ ((k + 1) / 2)` gates a side, literal form.
* L12318: from a bridge of the L-meta-9023 shape (as a hypothesis), a representation lower bound
  of `4 * 2 ^ k + 2 ^ k / d` for a family with an NP edge language puts NP outside P/poly.

New here:

* `side`, `sideCost`, `length_side_half`, `sideCost_le`: a literal block of exactly
  `sideCost k = 2 * 2 ^ k + 2 * 2 ^ (k / 2) + 2 * 2 ^ (k - k / 2) - 2 * k - 6` OR gates, at most
  `2 * 2 ^ k + 4 * 2 ^ (k - k / 2)`. For `N = 2 ^ k` that is `2 N + 4 sqrt N - 2 k - 6` (even `k`)
  or `2 N + 3 sqrt (2 N) - 2 k - 6` (odd `k`): an `O(sqrt N)` lower-order term, against
  `O(sqrt N log N)` in L-meta-9023. At `k = 12` it is `8418`.
* `bridge_lit`: `HasLitSize (k + l) (adjFun A) s → RepSizeAtMost A (s + sideCost k + sideCost l)`.
* `bridge_2s`: with L-meta-9020, `HasCircuitSize (k + l) (adjFun A) s` gives
  `RepSizeAtMost A (2 * s + sideCost k + sideCost l)`. `circuit_lower_of_rep_lower` is the
  contrapositive.
* `rep_restrict`, `pad`, `pad_lower`: a representation restricts to an initial block of rows and
  columns with the same gates, so padding a graph with isolated vertices (to reach `2 ^ k` a side)
  keeps every representation lower bound.
* `two_pow_le_sideCost`, `bridge_needs_more_than_2N`: from `k = 3` on, each literal block costs at
  least `2 * 2 ^ k` gates, so for `N ≤ 2 ^ k` the hypothesis `2 * s + sideCost k + sideCost k ≤ 2 N`
  of `circuit_lower_of_rep_lower` has no solution.
* `matching4_rep`, `crown4_rep`: the perfect matching and the crown on four vertices a side, at
  most `32` and `19` gates, as instances of `bridge_2s` and `bridge_lit`.

The literal block of one side with `k = k1 + k2` bits (`side`): the grid ORs `P a` (the low `k1`
bits of the vertex are `a`) and `Q b` (the high `k2` bits are `b`), `2 N - 2 ^ k1 - 2 ^ k2` gates,
then on each of the two one-hot families the halving block `lits` (`3 * 2 ^ p - 2 p - 3` gates on
`2 ^ p` wires), which puts every bit and its negation on a wire. Under `oneEach u v` exactly one
vertex wire of each side is on, so the negation of a bit is an OR of vertex wires and the whole
block is monotone. The literal circuit is then run with its input wires relabelled onto the
literal wires (`relabel_spec`).

Scope. Nothing here is a lower bound: the theorems are upper bounds on representations. Read
backwards, they say that only a representation lower bound above the two literal blocks, about
`4 N + O(sqrt N)` for a balanced graph with `N` vertices a side, becomes a circuit lower bound
for the adjacency function. The window `[2 N, 4 N]` is Jukna's Research Problem 1.38. The
project's merged crown bound `3 n + 1` (L-meta-18487) already lies inside it; the `2 N + 1` of
`PlaneLower` lies at its lower end.
-/

namespace PEqualNP.MetaComplexity.BridgeSharp

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Represents RepReads

/-! ## Wires

`wiresFrom` and its basic lemmas are the project's (`Helpers.wiresFrom`, `RepReads`). -/

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem getD_wiresFrom_of_lt (gs : List Gate) (w : List Bool) {i : ℕ} (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false :=
  getD_wiresFrom gs w i h

theorem any_congr_of {L : List ℕ} {f g : ℕ → Bool} (h : ∀ b ∈ L, f b = g b) :
    L.any f = L.any g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem any_range_map (n : ℕ) (F : ℕ → ℕ) (g : ℕ → Bool) :
    ((List.range n).map F).any g = decide (∃ b < n, g (F b) = true) := by
  rw [Bool.eq_iff_iff]
  simp [List.any_map, List.any_eq_true]

theorem getD_of_map_eq {O : List ℕ} {Ls : List (List ℕ)} {F : ℕ → Bool} {G : List ℕ → Bool}
    (h : O.map F = Ls.map G) (t : ℕ) (ht : t < Ls.length) :
    F (O.getD t 0) = G (Ls.getD t []) := by
  have hl : O.length = Ls.length := by simpa using congrArg List.length h
  have h2 := congrArg (fun L => L.getD t (F 0)) h
  rw [List.getD_map] at h2
  rw [h2, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
    List.getD_eq_getElem _ _ ht]

/-! ## OR chains and families of ORs -/

/-- An OR chain: OR the accumulator wire `acc` with each wire of `L` in turn; the gates
produce wires `p`, `p + 1`, and so on. -/
def orChain : ℕ → List ℕ → ℕ → List Gate
  | _, [], _ => []
  | acc, b :: L, p => ⟨GateOp.or, [acc, b]⟩ :: orChain p L (p + 1)

/-- The wire carrying the result of `orChain acc L p`. -/
def chainOut : ℕ → List ℕ → ℕ → ℕ
  | acc, [], _ => acc
  | _, _ :: L, p => chainOut p L (p + 1)

theorem length_orChain : ∀ (L : List ℕ) (acc p : ℕ), (orChain acc L p).length = L.length
  | [], _, _ => rfl
  | _ :: L, _, p => by simp [orChain, length_orChain L p (p + 1)]

theorem chainOut_lt : ∀ (L : List ℕ) (acc p : ℕ), acc < p → chainOut acc L p < p + L.length
  | [], acc, p, h => by simpa [chainOut] using h
  | _ :: L, _, p, _ => by
    have := chainOut_lt L p (p + 1) (by omega)
    simp only [chainOut, List.length_cons]; omega

theorem orChain_spec : ∀ (L : List ℕ) (acc p : ℕ) (w : List Bool), w.length = p → acc < p →
    (∀ b ∈ L, b < p) → (wiresFrom (orChain acc L p) w).getD (chainOut acc L p) false =
      (w.getD acc false || L.any fun b => w.getD b false)
  | [], acc, p, w, _, _, _ => by simp [orChain, chainOut, wiresFrom_nil]
  | b :: L, acc, p, w, hw, ha, hL => by
    have hb : b < p := hL b (by simp)
    have hL' : ∀ b' ∈ L, b' < p + 1 := fun b' h => by have := hL b' (by simp [h]); omega
    rw [orChain, chainOut, wiresFrom_cons,
      orChain_spec L p (p + 1) _ (by simp [hw]) (by omega) hL', getD_snoc,
      any_congr_of (g := fun b' => w.getD b' false)
        (fun b' h => List.getD_append _ _ _ _ (by have := hL b' (by simp [h]); omega))]
    simp [hw, GateOp.eval, Bool.or_assoc]

/-- The OR of the wires of `S`, as gates producing wires from `p` on (one constant gate when
`S` is empty). -/
def orSet (S : List ℕ) (p : ℕ) : List Gate :=
  match S with
  | [] => [⟨GateOp.or, []⟩]
  | a :: L => orChain a L p

/-- The wire carrying the OR of `S`. -/
def orSetOut (S : List ℕ) (p : ℕ) : ℕ :=
  match S with
  | [] => p
  | a :: L => chainOut a L p

theorem orSet_spec (S : List ℕ) (p : ℕ) (w : List Bool) (hw : w.length = p)
    (hS : ∀ b ∈ S, b < p) :
    (wiresFrom (orSet S p) w).getD (orSetOut S p) false = S.any fun b => w.getD b false := by
  cases S with
  | nil => simp [orSet, orSetOut, wiresFrom_cons, wiresFrom_nil, hw, GateOp.eval]
  | cons a L =>
    simp only [orSet, orSetOut]
    rw [orChain_spec L a p w hw (hS a (by simp)) (fun b h => hS b (by simp [h]))]
    simp

theorem orSetOut_lt (S : List ℕ) (p : ℕ) (hS : ∀ b ∈ S, b < p) :
    orSetOut S p < p + (orSet S p).length := by
  cases S with
  | nil => simp [orSet, orSetOut]
  | cons a L =>
    simp only [orSet, orSetOut, length_orChain]
    exact chainOut_lt L a p (hS a (by simp))

theorem length_orSet (S : List ℕ) (p : ℕ) (h : S ≠ []) : (orSet S p).length + 1 = S.length := by
  cases S with
  | nil => exact absurd rfl h
  | cons a L => simp [orSet, length_orChain]

/-- The ORs of the sets `Ls`, one after the other, from wire `p` on. -/
def orSets : List (List ℕ) → ℕ → List Gate
  | [], _ => []
  | S :: Ls, p => orSet S p ++ orSets Ls (p + (orSet S p).length)

/-- The wires carrying the ORs of `orSets Ls p`, in the order of `Ls`. -/
def orOuts : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | S :: Ls, p => orSetOut S p :: orOuts Ls (p + (orSet S p).length)

theorem length_orOuts : ∀ (Ls : List (List ℕ)) (p : ℕ), (orOuts Ls p).length = Ls.length
  | [], _ => rfl
  | S :: Ls, p => by simp [orOuts, length_orOuts Ls]

theorem length_orSets : ∀ (Ls : List (List ℕ)) (p : ℕ), (∀ S ∈ Ls, S ≠ []) →
    (orSets Ls p).length + Ls.length = (Ls.map List.length).sum
  | [], _, _ => rfl
  | S :: Ls, p, h => by
    have h1 := length_orSet S p (h S (by simp))
    have h2 := length_orSets Ls (p + (orSet S p).length) (fun S' hS' => h S' (by simp [hS']))
    simp only [orSets, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem orSets_spec : ∀ (Ls : List (List ℕ)) (p : ℕ) (w : List Bool), w.length = p →
    (∀ S ∈ Ls, ∀ b ∈ S, b < p) →
    (∀ q ∈ orOuts Ls p, q < p + (orSets Ls p).length) ∧
    (orOuts Ls p).map (fun q => (wiresFrom (orSets Ls p) w).getD q false) =
      Ls.map fun S => S.any fun b => w.getD b false
  | [], _, _, _, _ => by simp [orOuts, orSets]
  | S :: Ls, p, w, hw, hLs => by
    have hS : ∀ b ∈ S, b < p := hLs S (by simp)
    have hw1 : (wiresFrom (orSet S p) w).length = p + (orSet S p).length := by
      rw [length_wiresFrom, hw]
    obtain ⟨hB, hM⟩ := orSets_spec Ls (p + (orSet S p).length) (wiresFrom (orSet S p) w) hw1
      (fun S' hS' b hb => by have := hLs S' (by simp [hS']) b hb; omega)
    have hout := orSetOut_lt S p hS
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [orOuts, List.mem_cons] at hq
      simp only [orSets, List.length_append]
      rcases hq with hq | hq
      · omega
      · have := hB q hq; omega
    · simp only [orOuts, orSets, List.map_cons, wiresFrom_append]
      rw [hM, getD_wiresFrom_of_lt _ _ (by rw [hw1]; exact hout), orSet_spec S p w hw hS]
      congr 1
      apply List.map_congr_left
      intro S' hS'
      exact any_congr_of fun b hb =>
        getD_wiresFrom_of_lt _ _ (by rw [hw]; exact hLs S' (by simp [hS']) b hb)

/-! ## One-hot to literals by halving -/

/-- The sets of one halving step on the one-hot wires `P 0`, ..., `P (2 ^ (p + 1) - 1)`: the odd
ones (bit 0 is one), the even ones (bit 0 is zero), and the pairs `P (2 b)`, `P (2 b + 1)`. -/
def litSets (p : ℕ) (P : ℕ → ℕ) : List (List ℕ) :=
  ((List.range (2 ^ p)).map fun b => P (2 * b + 1)) ::
    ((List.range (2 ^ p)).map fun b => P (2 * b)) ::
      (List.range (2 ^ p)).map fun b => [P (2 * b), P (2 * b + 1)]

/-- The one-hot wires of the halved index, after one halving step. -/
def halve (p : ℕ) (P : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  fun b => (orOuts (litSets p P) q).getD (b + 2) 0

/-- From one-hot wires `P a`, `a < 2 ^ p`, the wires of every bit of the hot index and of its
negation, by halving. Gates produce wires from `q` on. -/
def lits : ℕ → (ℕ → ℕ) → ℕ → List Gate
  | 0, _, _ => []
  | p + 1, P, q =>
    orSets (litSets p P) q ++ lits p (halve p P q) (q + (orSets (litSets p P) q).length)

/-- The wire of `lits p P q` that is on exactly when bit `i` of the hot index equals `c`. -/
def litPos : ℕ → (ℕ → ℕ) → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _ => 0
  | p + 1, P, q, 0, c => (orOuts (litSets p P) q).getD (if c then 0 else 1) 0
  | p + 1, P, q, i + 1, c =>
    litPos p (halve p P q) (q + (orSets (litSets p P) q).length) i c

theorem litSets_mem (p : ℕ) (P : ℕ → ℕ) (q : ℕ) (hP : ∀ a < 2 ^ (p + 1), P a < q) :
    ∀ S ∈ litSets p P, ∀ b ∈ S, b < q := by
  have hX : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  intro S hS b hb
  simp only [litSets, List.mem_cons, List.mem_map, List.mem_range] at hS
  rcases hS with rfl | rfl | ⟨c, hc, rfl⟩
  · simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact hP _ (by omega)
  · simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact hP _ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hP _ (by omega)

theorem length_litSets (p : ℕ) (P : ℕ → ℕ) : (litSets p P).length = 2 ^ p + 2 := by
  simp [litSets]

theorem sum_range_const (n c : ℕ) : ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring

theorem length_orSets_litSets (p : ℕ) (P : ℕ → ℕ) (q : ℕ) :
    (orSets (litSets p P) q).length + 2 = 3 * 2 ^ p := by
  have h := length_orSets (litSets p P) q (by
    intro S hS
    simp only [litSets, List.mem_cons, List.mem_map, List.mem_range] at hS
    rcases hS with rfl | rfl | ⟨c, hc, rfl⟩
    · exact List.ne_nil_of_length_pos (by simp)
    · exact List.ne_nil_of_length_pos (by simp)
    · simp)
  rw [length_litSets] at h
  have hs : ((litSets p P).map List.length).sum = 2 ^ p + 2 ^ p + 2 ^ p * 2 := by
    simp only [litSets, List.map_cons, List.sum_cons, List.length_map, List.length_range,
      List.map_map, Function.comp_def, List.length_cons, List.length_nil]
    rw [sum_range_const]
    ring
  omega

theorem length_lits : ∀ (p : ℕ) (P : ℕ → ℕ) (q : ℕ), (lits p P q).length + 2 * p + 3 = 3 * 2 ^ p
  | 0, _, _ => by simp [lits]
  | p + 1, P, q => by
    have h1 := length_orSets_litSets p P q
    have h2 := length_lits p (halve p P q) (q + (orSets (litSets p P) q).length)
    simp only [lits, List.length_append]
    rw [pow_succ]
    omega

theorem any_onehot (n M u : ℕ) (F P : ℕ → ℕ) (w : List Bool) (hF : ∀ b < n, F b < M)
    (hv : ∀ a < M, w.getD (P a) false = decide (a = u)) :
    ((List.range n).map fun b => P (F b)).any (fun b => w.getD b false) =
      decide (∃ b < n, F b = u) := by
  rw [any_range_map, decide_eq_decide]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [hv _ (hF b hb)] at h
    exact ⟨b, hb, of_decide_eq_true h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, by rw [hv _ (hF b hb)]; exact decide_eq_true h⟩

theorem lits_spec : ∀ (p : ℕ) (P : ℕ → ℕ) (q : ℕ) (w : List Bool) (u : ℕ), w.length = q →
    u < 2 ^ p → (∀ a < 2 ^ p, P a < q) → (∀ a < 2 ^ p, w.getD (P a) false = decide (a = u)) →
    ∀ i < p, ∀ c : Bool, litPos p P q i c < q + (lits p P q).length ∧
      (wiresFrom (lits p P q) w).getD (litPos p P q i c) false = (u.testBit i == c)
  | 0, _, _, _, _, _, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | p + 1, P, q, w, u, hw, hu, hP, hv, i, hi, c => by
    have hX : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
    obtain ⟨hB, hM⟩ := orSets_spec (litSets p P) q w hw (litSets_mem p P q hP)
    have hlen : (litSets p P).length = 2 ^ p + 2 := length_litSets p P
    have val : ∀ t < 2 ^ p + 2,
        (wiresFrom (orSets (litSets p P) q) w).getD ((orOuts (litSets p P) q).getD t 0) false =
          ((litSets p P).getD t []).any fun b => w.getD b false :=
      fun t ht => getD_of_map_eq hM t (by rw [hlen]; exact ht)
    have hw1 : (wiresFrom (orSets (litSets p P) q) w).length =
        q + (orSets (litSets p P) q).length := by rw [length_wiresFrom, hw]
    have hmem : ∀ t < 2 ^ p + 2,
        (orOuts (litSets p P) q).getD t 0 < q + (orSets (litSets p P) q).length := by
      intro t ht
      apply hB
      rw [List.getD_eq_getElem _ _ (by rw [length_orOuts, hlen]; exact ht)]
      exact List.getElem_mem _
    have hv' : ∀ b < 2 ^ p, (wiresFrom (orSets (litSets p P) q) w).getD (halve p P q b) false =
        decide (b = u / 2) := by
      intro b hb
      rw [halve, val (b + 2) (by omega)]
      have : (litSets p P).getD (b + 2) [] = [P (2 * b), P (2 * b + 1)] := by
        simp [litSets, List.getD_eq_getElem?_getD, List.getElem?_range hb]
      rw [this]
      simp only [List.any_cons, List.any_nil, Bool.or_false, hv (2 * b) (by omega),
        hv (2 * b + 1) (by omega)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    have ih := lits_spec p (halve p P q) _ _ (u / 2) hw1 (by omega)
      (fun b hb => hmem (b + 2) (by omega)) hv'
    rcases i with _ | i
    · have ht : (if c then 0 else 1) < 2 ^ p + 2 := by split <;> omega
      have hpos := hmem _ ht
      refine ⟨by simp only [litPos, lits, List.length_append]; omega, ?_⟩
      simp only [litPos, lits]
      rw [wiresFrom_append, getD_wiresFrom_of_lt _ _ (by rw [hw1]; exact hpos), val _ ht]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, litSets, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [any_onehot (2 ^ p) (2 ^ (p + 1)) u (fun b => 2 * b) P w (fun b hb => by omega) hv,
          Nat.testBit_zero]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, beq_iff_eq, decide_eq_false_iff_not]
        constructor
        · rintro ⟨b, -, rfl⟩; omega
        · intro h; exact ⟨u / 2, by omega, by omega⟩
      · simp only [↓reduceIte, litSets, List.getD_cons_zero]
        rw [any_onehot (2 ^ p) (2 ^ (p + 1)) u (fun b => 2 * b + 1) P w (fun b hb => by omega)
          hv, Nat.testBit_zero]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨b, -, rfl⟩; omega
        · intro h; exact ⟨u / 2, by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := ih i (by omega) c
      refine ⟨by simp only [litPos, lits, List.length_append]; omega, ?_⟩
      simp only [litPos, lits]
      rw [wiresFrom_append, h2, Nat.testBit_succ]

/-! ## The literal block of one side -/

theorem any_range_val (n : ℕ) (G : ℕ → ℕ) (w : List Bool) (V : ℕ → Prop) [DecidablePred V]
    (hv : ∀ b < n, w.getD (G b) false = decide (V b)) :
    ((List.range n).map G).any (fun b => w.getD b false) = decide (∃ b < n, V b) := by
  rw [any_range_map, decide_eq_decide]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [hv b hb] at h
    exact ⟨b, hb, of_decide_eq_true h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, by rw [hv b hb]; exact decide_eq_true h⟩

theorem grid_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a + A * b < A * B := by
  have : A * (b + 1) ≤ A * B := Nat.mul_le_mul_left A hb
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem grid_eq_iff {a b u A : ℕ} (ha : a < A) : a + A * b = u ↔ u % A = a ∧ u / A = b := by
  have hA : 0 < A := by omega
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt ha, Nat.zero_add]
  · rintro ⟨h1, h2⟩
    have := Nat.mod_add_div u A
    rw [h1, h2] at this
    exact this

/-- The grid ORs of one side whose vertex `j = a + 2 ^ k1 * b` is on wire `o + j`: first `P a`
for `a < 2 ^ k1` (the OR over `b`), then `Q b` for `b < 2 ^ k2` (the OR over `a`). -/
def gridSets (o k1 k2 : ℕ) : List (List ℕ) :=
  (List.range (2 ^ k1)).map (fun a => (List.range (2 ^ k2)).map fun b => o + a + 2 ^ k1 * b) ++
    (List.range (2 ^ k2)).map (fun b => (List.range (2 ^ k1)).map fun a => o + a + 2 ^ k1 * b)

/-- The first wire after the grid ORs. -/
def gridEnd (o k1 k2 q : ℕ) : ℕ := q + (orSets (gridSets o k1 k2) q).length

/-- The wire of `P a`. -/
def lowWire (o k1 k2 q : ℕ) : ℕ → ℕ := fun a => (orOuts (gridSets o k1 k2) q).getD a 0

/-- The wire of `Q b`. -/
def highWire (o k1 k2 q : ℕ) : ℕ → ℕ :=
  fun b => (orOuts (gridSets o k1 k2) q).getD (2 ^ k1 + b) 0

/-- The first wire after the halving block of the low bits. -/
def lowEnd (o k1 k2 q : ℕ) : ℕ :=
  gridEnd o k1 k2 q + (lits k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q)).length

/-- The literal block of one side, gates from wire `q` on. -/
def side (o k1 k2 q : ℕ) : List Gate :=
  orSets (gridSets o k1 k2) q ++ (lits k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q) ++
    lits k2 (highWire o k1 k2 q) (lowEnd o k1 k2 q))

/-- The wire of `side o k1 k2 q` that is on exactly when bit `i` of the vertex equals `c`. -/
def sidePos (o k1 k2 q i : ℕ) (c : Bool) : ℕ :=
  if i < k1 then litPos k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q) i c
  else litPos k2 (highWire o k1 k2 q) (lowEnd o k1 k2 q) (i - k1) c

theorem length_side (o k1 k2 q : ℕ) :
    (side o k1 k2 q).length + 2 * (k1 + k2) + 6 =
      2 * (2 ^ k1 * 2 ^ k2) + 2 * 2 ^ k1 + 2 * 2 ^ k2 := by
  have h := length_orSets (gridSets o k1 k2) q (by
    intro S hS
    simp only [gridSets, List.mem_append, List.mem_map, List.mem_range] at hS
    rcases hS with ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩ <;> exact List.ne_nil_of_length_pos (by simp))
  have hs : ((gridSets o k1 k2).map List.length).sum = 2 ^ k1 * 2 ^ k2 + 2 ^ k2 * 2 ^ k1 := by
    simp only [gridSets, List.map_append, List.map_map, Function.comp_def, List.length_map,
      List.length_range, List.sum_append]
    rw [sum_range_const, sum_range_const]
  have hl : (gridSets o k1 k2).length = 2 ^ k1 + 2 ^ k2 := by simp [gridSets]
  have h1 := length_lits k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q)
  have h2 := length_lits k2 (highWire o k1 k2 q) (lowEnd o k1 k2 q)
  rw [hs, hl, Nat.mul_comm (2 ^ k2)] at h
  simp only [side, List.length_append]
  omega

/-- What one literal block computes: if exactly vertex wire `o + u` is on among `o, ...`, then for
every bit `i` and value `c` the wire `sidePos o k1 k2 q i c` is on exactly when bit `i` of `u` is
`c`. -/
theorem side_spec (o k1 k2 q : ℕ) (w : List Bool) (u : ℕ) (hw : w.length = q)
    (hq : o + 2 ^ k1 * 2 ^ k2 ≤ q) (hu : u < 2 ^ k1 * 2 ^ k2)
    (hv : ∀ j < 2 ^ k1 * 2 ^ k2, w.getD (o + j) false = decide (j = u)) :
    ∀ i < k1 + k2, ∀ c : Bool, sidePos o k1 k2 q i c < q + (side o k1 k2 q).length ∧
      (wiresFrom (side o k1 k2 q) w).getD (sidePos o k1 k2 q i c) false = (u.testBit i == c) := by
  have hA : 0 < 2 ^ k1 := by positivity
  have hB : 0 < 2 ^ k2 := by positivity
  have e1 : lowEnd o k1 k2 q = gridEnd o k1 k2 q +
      (lits k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q)).length := rfl
  have e2 : gridEnd o k1 k2 q = q + (orSets (gridSets o k1 k2) q).length := rfl
  have hmemG : ∀ S ∈ gridSets o k1 k2, ∀ b ∈ S, b < q := by
    intro S hS j hj
    simp only [gridSets, List.mem_append, List.mem_map, List.mem_range] at hS
    rcases hS with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨b, hb, rfl⟩ := hj
      have := grid_lt ha hb
      omega
    · simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨a, ha, rfl⟩ := hj
      have := grid_lt ha hb
      omega
  obtain ⟨hBd, hM⟩ := orSets_spec (gridSets o k1 k2) q w hw hmemG
  have hlenG : (gridSets o k1 k2).length = 2 ^ k1 + 2 ^ k2 := by simp [gridSets]
  have hw1 : (wiresFrom (orSets (gridSets o k1 k2) q) w).length = gridEnd o k1 k2 q := by
    rw [length_wiresFrom, hw]; rfl
  have val : ∀ t < 2 ^ k1 + 2 ^ k2,
      (wiresFrom (orSets (gridSets o k1 k2) q) w).getD ((orOuts (gridSets o k1 k2) q).getD t 0)
        false = ((gridSets o k1 k2).getD t []).any fun b => w.getD b false :=
    fun t ht => getD_of_map_eq hM t (by rw [hlenG]; exact ht)
  have hmem : ∀ t < 2 ^ k1 + 2 ^ k2,
      (orOuts (gridSets o k1 k2) q).getD t 0 < gridEnd o k1 k2 q := by
    intro t ht
    apply hBd
    rw [List.getD_eq_getElem _ _ (by rw [length_orOuts, hlenG]; exact ht)]
    exact List.getElem_mem _
  have hlow : ∀ a < 2 ^ k1, (wiresFrom (orSets (gridSets o k1 k2) q) w).getD
      (lowWire o k1 k2 q a) false = decide (a = u % 2 ^ k1) := by
    intro a ha
    rw [lowWire, val a (by omega)]
    have : (gridSets o k1 k2).getD a [] =
        (List.range (2 ^ k2)).map fun b => o + a + 2 ^ k1 * b := by
      rw [gridSets, List.getD_append _ _ _ _ (by simpa using ha)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range ha]
    rw [this, any_range_val (2 ^ k2) _ w (fun b => a + 2 ^ k1 * b = u)
      (fun b hb => by rw [Nat.add_assoc]; exact hv _ (grid_lt ha hb)), decide_eq_decide]
    constructor
    · rintro ⟨b, -, h⟩
      exact ((grid_eq_iff ha).mp h).1.symm
    · intro h
      exact ⟨u / 2 ^ k1, (Nat.div_lt_iff_lt_mul hA).mpr (by rw [Nat.mul_comm]; exact hu),
        (grid_eq_iff ha).mpr ⟨h.symm, rfl⟩⟩
  have hhigh : ∀ b < 2 ^ k2, (wiresFrom (orSets (gridSets o k1 k2) q) w).getD
      (highWire o k1 k2 q b) false = decide (b = u / 2 ^ k1) := by
    intro b hb
    rw [highWire, val (2 ^ k1 + b) (by omega)]
    have : (gridSets o k1 k2).getD (2 ^ k1 + b) [] =
        (List.range (2 ^ k1)).map fun a => o + a + 2 ^ k1 * b := by
      rw [gridSets, List.getD_append_right _ _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hb]
    rw [this, any_range_val (2 ^ k1) _ w (fun a => a + 2 ^ k1 * b = u)
      (fun a ha => by rw [Nat.add_assoc]; exact hv _ (grid_lt ha hb)), decide_eq_decide]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ((grid_eq_iff ha).mp h).2.symm
    · intro h
      exact ⟨u % 2 ^ k1, Nat.mod_lt _ hA, (grid_eq_iff (Nat.mod_lt _ hA)).mpr ⟨rfl, h.symm⟩⟩
  have hL := lits_spec k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q) _ (u % 2 ^ k1) hw1
    (Nat.mod_lt _ hA) (fun a ha => hmem a (by omega)) hlow
  have hw2 : (wiresFrom (lits k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q))
      (wiresFrom (orSets (gridSets o k1 k2) q) w)).length = lowEnd o k1 k2 q := by
    rw [length_wiresFrom, hw1]; rfl
  have hhigh2 : ∀ b < 2 ^ k2, (wiresFrom (lits k1 (lowWire o k1 k2 q) (gridEnd o k1 k2 q))
      (wiresFrom (orSets (gridSets o k1 k2) q) w)).getD (highWire o k1 k2 q b) false =
        decide (b = u / 2 ^ k1) := by
    intro b hb
    rw [getD_wiresFrom_of_lt _ _ (by rw [hw1]; exact hmem _ (by omega))]
    exact hhigh b hb
  have hH := lits_spec k2 (highWire o k1 k2 q) (lowEnd o k1 k2 q) _ (u / 2 ^ k1) hw2
    ((Nat.div_lt_iff_lt_mul hA).mpr (by rw [Nat.mul_comm]; exact hu))
    (fun b hb => lt_of_lt_of_le (hmem (2 ^ k1 + b) (by omega)) (by rw [e1]; omega)) hhigh2
  intro i hi c
  unfold sidePos
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hL i h c
    constructor
    · simp only [side, List.length_append]
      omega
    · rw [side, wiresFrom_append, wiresFrom_append,
        getD_wiresFrom_of_lt _ _ (by rw [hw2]; omega), h2,
        Nat.testBit_mod_two_pow]
      simp [h]
  · obtain ⟨h1, h2⟩ := hH (i - k1) (by omega) c
    constructor
    · simp only [side, List.length_append]
      omega
    · rw [side, wiresFrom_append, wiresFrom_append, h2, Nat.testBit_div_two_pow,
        Nat.sub_add_cancel (by omega)]

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD i false = if h : i < n then x ⟨i, h⟩ else false := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · exact List.getD_eq_default _ _ (by simp; omega)

/-! ## Composition: relabelling the wires of a circuit -/

/-- The gate `g` reading the wires `ρ i` in place of the wires `i`. -/
def relabel (ρ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩

/-- Running a circuit with its wires relabelled: the input wires `i` are found at `ρ i` among the
wires `w`, and gate wire `x.length + t` is moved to `w.length + t`. -/
theorem relabel_spec (x w : List Bool) (ρ : ℕ → ℕ)
    (hρ : ∀ i, x.length ≤ i → ρ i = w.length + (i - x.length))
    (hin : ∀ i < x.length, ρ i < w.length ∧ w.getD (ρ i) false = x.getD i false) :
    ∀ (gs : List Gate) (i : ℕ),
      (wiresFrom (gs.map (relabel ρ)) w).getD (ρ i) false = (wiresFrom gs x).getD i false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    simp only [List.map_nil, wiresFrom_nil]
    by_cases h : i < x.length
    · exact (hin i h).2
    · rw [hρ i (by omega), List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by omega)]
  | append_singleton gs g ih =>
    intro i
    rw [List.map_append, List.map_singleton, wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, List.length_map]
    have he : (relabel ρ g).op.eval ((relabel ρ g).inputs.map fun i =>
        (wiresFrom (gs.map (relabel ρ)) w).getD i false) =
          g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false) := by
      simp only [relabel, List.map_map, Function.comp_def, ih]
    split_ifs with h1 h2 h2
    · exact he
    · exfalso
      by_cases h : i < x.length
      · have := (hin i h).1; omega
      · have := hρ i (by omega); omega
    · exfalso
      have := hρ i (by omega); omega
    · exact ih i

/-! ## Gates of the literal block are OR gates of fan-in two -/

/-- Every gate is an OR gate reading at most two wires. -/
def OrGates (gs : List Gate) : Prop := ∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2

theorem orGates_append {a b : List Gate} (ha : OrGates a) (hb : OrGates b) : OrGates (a ++ b) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

theorem orGates_orChain : ∀ (L : List ℕ) (acc p : ℕ), OrGates (orChain acc L p)
  | [], _, _ => by simp [OrGates, orChain]
  | b :: L, acc, p => by
    intro g hg
    simp only [orChain, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · exact orGates_orChain L p (p + 1) g hg

theorem orGates_orSet (S : List ℕ) (p : ℕ) : OrGates (orSet S p) := by
  cases S with
  | nil => simp [OrGates, orSet]
  | cons a L => exact orGates_orChain L a p

theorem orGates_orSets : ∀ (Ls : List (List ℕ)) (p : ℕ), OrGates (orSets Ls p)
  | [], _ => by simp [OrGates, orSets]
  | S :: Ls, p => orGates_append (orGates_orSet S p) (orGates_orSets Ls _)

theorem orGates_lits : ∀ (p : ℕ) (P : ℕ → ℕ) (q : ℕ), OrGates (lits p P q)
  | 0, _, _ => by simp [OrGates, lits]
  | p + 1, P, q => orGates_append (orGates_orSets _ _) (orGates_lits p _ _)

theorem orGates_side (o k1 k2 q : ℕ) : OrGates (side o k1 k2 q) :=
  orGates_append (orGates_orSets _ _) (orGates_append (orGates_lits _ _ _) (orGates_lits _ _ _))

/-! ## The input `oneEach` and the adjacency function -/

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u ∨ i = n + v) := by
  have hu := u.2
  have hv := v.2
  unfold oneEach
  by_cases h : i < n
  · rw [List.getD_append _ _ _ _ (by simpa using h), getD_ofFn]
    simp only [h, ↓reduceDIte]
    rw [decide_eq_decide, Fin.ext_iff]
    simp only
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn, getD_ofFn]
    split_ifs with h2
    · rw [decide_eq_decide, Fin.ext_iff]
      simp only
      omega
    · symm
      rw [decide_eq_false_iff_not]
      omega

theorem tableIndex_succ' {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt' : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ', pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex' : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt' (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ']
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

theorem tableIndex_testBit {k u : ℕ} (hu : u < 2 ^ k) :
    tableIndex (fun i : Fin k => u.testBit i) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact testBit_tableIndex' (fun i : Fin k => u.testBit i) ⟨i, hi⟩
  · have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt' _) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hp)]

theorem adjFun_bits {k l : ℕ} (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool) (u : Fin (2 ^ k))
    (v : Fin (2 ^ l)) :
    adjFun A (fun i : Fin (k + l) =>
      if (i : ℕ) < k then (u : ℕ).testBit i else (v : ℕ).testBit (i - k)) = A u v := by
  unfold adjFun
  congr 1
  · apply Fin.ext
    have : (fun i : Fin k => if ((Fin.castAdd l i : Fin (k + l)) : ℕ) < k then
        (u : ℕ).testBit (Fin.castAdd l i) else (v : ℕ).testBit ((Fin.castAdd l i : ℕ) - k)) =
        fun i : Fin k => (u : ℕ).testBit i := by
      funext i
      simp [i.2]
    rw [this, tableIndex_testBit u.2]
    simp
  · apply Fin.ext
    have : (fun j : Fin l => if ((Fin.natAdd k j : Fin (k + l)) : ℕ) < k then
        (u : ℕ).testBit (Fin.natAdd k j) else (v : ℕ).testBit ((Fin.natAdd k j : ℕ) - k)) =
        fun j : Fin l => (v : ℕ).testBit j := by
      funext j
      simp
    rw [this, tableIndex_testBit v.2]
    simp

/-! ## The bridge circuit -/

/-- The number of input wires, `2 ^ k` left vertices then `2 ^ l` right vertices. -/
def bStart (k l : ℕ) : ℕ := 2 ^ k + 2 ^ l

/-- The literal block of the left side, split in halves of `k / 2` and `k - k / 2` bits. -/
def leftSide (k l : ℕ) : List Gate := side 0 (k / 2) (k - k / 2) (bStart k l)

/-- The first wire of the literal block of the right side. -/
def rightStart (k l : ℕ) : ℕ := bStart k l + (leftSide k l).length

/-- The literal block of the right side. -/
def rightSide (k l : ℕ) : List Gate := side (2 ^ k) (l / 2) (l - l / 2) (rightStart k l)

/-- The first wire after both literal blocks. -/
def bBase (k l : ℕ) : ℕ := rightStart k l + (rightSide k l).length

/-- The wire that is on exactly when bit `j` of the input equals `c`; bits `j < k` are those of the left
vertex and bits `k + j'` those of the right vertex. -/
def bitWire (k l j : ℕ) (c : Bool) : ℕ :=
  if j < k then sidePos 0 (k / 2) (k - k / 2) (bStart k l) j c
  else sidePos (2 ^ k) (l / 2) (l - l / 2) (rightStart k l) (j - k) c

/-- Where the bridge circuit reads wire `i` of a literal circuit on `k + l` bits: the bits, the
negated bits, then its gates after both literal blocks. -/
def bRho (k l i : ℕ) : ℕ :=
  if i < k + l then bitWire k l i true
  else if i < 2 * (k + l) then bitWire k l (i - (k + l)) false
  else bBase k l + (i - 2 * (k + l))

/-- The bridge circuit of a literal circuit `D` on `k + l` bits. -/
def bridgeCircuit (k l : ℕ) (D : Circuit) : Circuit :=
  ⟨leftSide k l ++ rightSide k l ++ D.gates.map (relabel (bRho k l)), bRho k l D.output⟩

/-- The gates of the literal block of a side with `2 ^ k` vertices. -/
def sideCost (k : ℕ) : ℕ := 2 * 2 ^ k + 2 * 2 ^ (k / 2) + 2 * 2 ^ (k - k / 2) - 2 * k - 6

/-- The literal block of a side with `2 ^ k` vertices, split in halves, has exactly `sideCost k`
gates. -/
theorem length_side_half (o k q : ℕ) : (side o (k / 2) (k - k / 2) q).length = sideCost k := by
  have h := length_side o (k / 2) (k - k / 2) q
  have hk : 2 ^ (k / 2) * 2 ^ (k - k / 2) = 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [hk] at h
  unfold sideCost
  omega

/-- The bridge circuit of a literal circuit `D` for `adjFun A` represents `A`. -/
theorem bridgeCircuit_represents {k l : ℕ} (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool) (D : Circuit)
    (hD : ∀ x : Fin (k + l) → Bool, D.eval (List.ofFn x ++ List.ofFn fun i => !x i) = adjFun A x) :
    Represents A (bridgeCircuit k l D) := by
  intro u v
  have hu := u.2
  have hv := v.2
  have hk : 2 ^ (k / 2) * 2 ^ (k - k / 2) = 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hl : 2 ^ (l / 2) * 2 ^ (l - l / 2) = 2 ^ l := by rw [← pow_add]; congr 1; omega
  have hw0 : (oneEach u v).length = bStart k l := by simp [oneEach, bStart]
  have hL := side_spec 0 (k / 2) (k - k / 2) (bStart k l) (oneEach u v) u hw0
    (by rw [hk]; unfold bStart; omega) (by rw [hk]; exact hu)
    (fun j hj => by
      rw [hk] at hj
      rw [oneEach_getD, decide_eq_decide]
      omega)
  have hw1 : (wiresFrom (leftSide k l) (oneEach u v)).length = rightStart k l := by
    rw [length_wiresFrom, hw0]; rfl
  have hR := side_spec (2 ^ k) (l / 2) (l - l / 2) (rightStart k l)
    (wiresFrom (leftSide k l) (oneEach u v)) v hw1
    (by rw [hl]; unfold rightStart bStart; omega) (by rw [hl]; exact hv)
    (fun j hj => by
      rw [hl] at hj
      rw [getD_wiresFrom_of_lt _ _ (by rw [hw0]; unfold bStart; omega), oneEach_getD,
        decide_eq_decide]
      omega)
  have hW2 : (wiresFrom (rightSide k l) (wiresFrom (leftSide k l) (oneEach u v))).length =
      bBase k l := by rw [length_wiresFrom, hw1]; rfl
  have e1 : rightStart k l = bStart k l + (side 0 (k / 2) (k - k / 2) (bStart k l)).length := rfl
  have e2 : bBase k l = rightStart k l +
      (side (2 ^ k) (l / 2) (l - l / 2) (rightStart k l)).length := rfl
  have hbit : ∀ j < k + l, ∀ c : Bool,
      bitWire k l j c < bBase k l ∧
      (wiresFrom (rightSide k l) (wiresFrom (leftSide k l) (oneEach u v))).getD
        (bitWire k l j c) false =
          ((if j < k then (u : ℕ).testBit j else (v : ℕ).testBit (j - k)) == c) := by
    intro j hj c
    unfold bitWire
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hL j (by omega) c
      refine ⟨by omega, ?_⟩
      rw [getD_wiresFrom_of_lt _ _ (by rw [hw1, e1]; exact h1)]
      exact h2
    · obtain ⟨h1, h2⟩ := hR (j - k) (by omega) c
      exact ⟨by omega, h2⟩
  let x : Fin (k + l) → Bool := fun i => if (i : ℕ) < k then (u : ℕ).testBit i
    else (v : ℕ).testBit (i - k)
  have hX : (List.ofFn x ++ List.ofFn fun i => !x i).length = 2 * (k + l) := by simp; ring
  have key := relabel_spec (List.ofFn x ++ List.ofFn fun i => !x i)
    (wiresFrom (rightSide k l) (wiresFrom (leftSide k l) (oneEach u v))) (bRho k l)
    (fun i hi => by
      rw [hX] at hi
      rw [hW2, hX]
      unfold bRho
      have h1 : ¬ i < k + l := by omega
      have h2 : ¬ i < 2 * (k + l) := by omega
      simp only [h1, h2, ↓reduceIte])
    (fun i hi => by
      rw [hX] at hi
      rw [hW2]
      unfold bRho
      by_cases h : i < k + l
      · simp only [h, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hbit i h true
        refine ⟨h1, ?_⟩
        rw [h2, List.getD_append _ _ _ _ (by simpa using h), getD_ofFn]
        simp [x, h]
      · simp only [h, hi, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hbit (i - (k + l)) (by omega) false
        refine ⟨h1, ?_⟩
        have h3 : i - (k + l) < k + l := by omega
        rw [h2, List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn, getD_ofFn]
        simp [x, h3])
    D.gates D.output
  show (wiresFrom (leftSide k l ++ rightSide k l ++ D.gates.map (relabel (bRho k l)))
    (oneEach u v)).getD (bRho k l D.output) false = A u v
  rw [wiresFrom_append, wiresFrom_append, key, ← adjFun_bits A u v, ← hD x]
  rfl

/-- **The bridge theorem, literal form.** If the adjacency function of `A` (on `k + l` bits) has
a circuit of `s` AND and OR gates of fan-in two over the bits and their negations, then `A` has
a one-a-side representation with `s + sideCost k + sideCost l` AND and OR gates of fan-in two. -/
theorem bridge_lit {k l s : ℕ} (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool)
    (h : HasLitSize (k + l) (adjFun A) s) : RepSizeAtMost A (s + sideCost k + sideCost l) := by
  obtain ⟨D, hDm, hDs, hDf⟩ := h
  refine ⟨bridgeCircuit k l D, ?_, ?_, bridgeCircuit_represents A D hDf⟩
  · intro g hg
    simp only [bridgeCircuit, List.mem_append, List.mem_map] at hg
    rcases hg with (hg | hg) | ⟨g', hg', rfl⟩
    · have := orGates_side 0 (k / 2) (k - k / 2) (bStart k l) g hg
      simp [this.1, this.2]
    · have := orGates_side (2 ^ k) (l / 2) (l - l / 2) (rightStart k l) g hg
      simp [this.1, this.2]
    · exact ⟨(hDm g' hg').1, by simpa [relabel] using (hDm g' hg').2⟩
  · simp only [Circuit.size, bridgeCircuit, List.length_append, List.length_map]
    simp only [Circuit.size] at hDs
    have h1 := length_side_half 0 k (bStart k l)
    have h2 := length_side_half (2 ^ k) l (rightStart k l)
    unfold leftSide rightSide
    omega

/-- **The bridge theorem, circuit form.** If the adjacency function of `A` has a circuit of `s`
AND, OR and NOT gates of fan-in two (NOT gates anywhere, all counted), then `A` has a one-a-side
representation with `2 s + sideCost k + sideCost l` AND and OR gates of fan-in two. The `2 s` is
the project's dual rail, L-meta-9020. -/
theorem bridge_2s {k l s : ℕ} (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool)
    (h : HasCircuitSize (k + l) (adjFun A) s) :
    RepSizeAtMost A (2 * s + sideCost k + sideCost l) :=
  bridge_lit A (PEqualNP.Outside.L_meta_9020 (k + l) s _ h)

/-- `RepSizeAtMost` is monotone in the size. The same statement as `Threshold.rep_mono`, restated
so that this module does not depend on the threshold module. -/
theorem repSizeAtMost_mono {n m : ℕ} {A : Fin n → Fin m → Bool} {r r' : ℕ}
    (h : RepSizeAtMost A r) (hr : r ≤ r') : RepSizeAtMost A r' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hr, h3⟩

/-- The contrapositive: a representation lower bound is a circuit lower bound for the adjacency
function, after paying for the literal blocks. If no circuit of `r` gates represents `A` and
`2 s + sideCost k + sideCost l ≤ r`, then `adjFun A` has no circuit of `s` gates. -/
theorem circuit_lower_of_rep_lower {k l s r : ℕ} (A : Fin (2 ^ k) → Fin (2 ^ l) → Bool)
    (hrep : ¬ RepSizeAtMost A r) (hs : 2 * s + sideCost k + sideCost l ≤ r) :
    ¬ HasCircuitSize (k + l) (adjFun A) s :=
  fun h => hrep (repSizeAtMost_mono (bridge_2s A h) hs)

/-- A literal block costs at most `2 * 2 ^ k + 4 * 2 ^ (k - k / 2)` gates: for `N = 2 ^ k`, at most
`2 N + 4 sqrt N` (even `k`) or `2 N + 4 sqrt (2 N)` (odd `k`). -/
theorem sideCost_le (k : ℕ) : sideCost k ≤ 2 * 2 ^ k + 4 * 2 ^ (k - k / 2) := by
  have : 2 ^ (k / 2) ≤ 2 ^ (k - k / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold sideCost
  omega

/-! ## Instances: the matching and the crown on four vertices a side -/

/-- Equality of the two-bit numbers `x0 x1` and `x2 x3` (least significant bit first): two XORs
`(a OR b) AND NOT (a AND b)`, their OR, and a NOT. Ten gates. -/
def eqCircuit2 : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [8, 10]⟩,
    ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.not, [12]⟩], 13⟩

/-- `eqCircuit2` computes the adjacency function of the matching on four vertices a side in ten
gates. -/
theorem matching4_circuit :
    HasCircuitSize (2 + 2) (adjFun (fun u v : Fin (2 ^ 2) => decide (u = v))) 10 := by
  refine ⟨eqCircuit2, ?_, le_refl _, ?_⟩
  · intro g hg
    simp only [eqCircuit2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide

/-- The perfect matching on four vertices a side, from `bridge_2s`: at most
`2 * 10 + 6 + 6 = 32` gates. -/
theorem matching4_rep : RepSizeAtMost (fun u v : Fin 4 => decide (u = v)) 32 :=
  repSizeAtMost_mono (bridge_2s (k := 2) (l := 2) _ matching4_circuit) (by decide)

/-- Inequality of `x0 x1` and `x2 x3` over the literals (wires `4` to `7` are the negations):
`(a AND NOT b) OR (NOT a AND b)` per bit and their OR. Seven gates. -/
def neqLit2 : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [10, 13]⟩], 14⟩

/-- `neqLit2` computes the adjacency function of the crown on four vertices a side in seven
literal gates. -/
theorem crown4_lit : HasLitSize (2 + 2) (adjFun (fun u v : Fin (2 ^ 2) => decide (u ≠ v))) 7 := by
  refine ⟨neqLit2, ?_, le_refl _, ?_⟩
  · intro g hg
    simp only [neqLit2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide

/-- The crown on four vertices a side, from the literal form of the bridge theorem: at most
`7 + 6 + 6 = 19` gates. -/
theorem crown4_rep : RepSizeAtMost (fun u v : Fin 4 => decide (u ≠ v)) 19 :=
  repSizeAtMost_mono (bridge_lit (k := 2) (l := 2) _ crown4_lit) (by decide)

/-! ## Padding: restricting a representation to a block of rows and columns -/

/-- `relabel_spec` where some input wires may be sent to a wire that never exists (at least
`w.length + G` with `G` gates), when they read `false`. -/
theorem relabel_spec_gen (x w : List Bool) (ρ : ℕ → ℕ) (G : ℕ)
    (hρ : ∀ i, x.length ≤ i → ρ i = w.length + (i - x.length))
    (hin : ∀ i < x.length, (ρ i < w.length ∧ w.getD (ρ i) false = x.getD i false) ∨
      (w.length + G ≤ ρ i ∧ x.getD i false = false)) :
    ∀ (gs : List Gate), gs.length ≤ G → ∀ i : ℕ,
      (wiresFrom (gs.map (relabel ρ)) w).getD (ρ i) false = (wiresFrom gs x).getD i false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ i
    simp only [List.map_nil, wiresFrom_nil]
    by_cases h : i < x.length
    · rcases hin i h with h1 | h1
      · exact h1.2
      · rw [List.getD_eq_default _ _ (by omega), h1.2]
    · rw [hρ i (by omega), List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by omega)]
  | append_singleton gs g ih =>
    intro hG i
    simp only [List.length_append, List.length_singleton] at hG
    have ih' := ih (by omega)
    rw [List.map_append, List.map_singleton, wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, List.length_map]
    have he : (relabel ρ g).op.eval ((relabel ρ g).inputs.map fun i =>
        (wiresFrom (gs.map (relabel ρ)) w).getD i false) =
          g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false) := by
      simp only [relabel, List.map_map, Function.comp_def, ih']
    split_ifs with h1 h2 h2
    · exact he
    · exfalso
      by_cases h : i < x.length
      · rcases hin i h with h3 | h3
        · omega
        · omega
      · have := hρ i (by omega); omega
    · exfalso
      have := hρ i (by omega); omega
    · exact ih' i

/-- If `A` is the block of `B` on the first `n` rows and `m` columns, a representation of `B` is
turned into one of `A` with the same gates (the other rows and columns read a wire that never
exists, so `false`). -/
theorem rep_restrict {n m n' m' : ℕ} (A : Fin n → Fin m → Bool) (B : Fin n' → Fin m' → Bool)
    (hn : n ≤ n') (hm : m ≤ m')
    (hAB : ∀ (u : Fin n) (v : Fin m), B (Fin.castLE hn u) (Fin.castLE hm v) = A u v) {r : ℕ}
    (h : RepSizeAtMost B r) : RepSizeAtMost A r := by
  obtain ⟨C, hCm, hCs, hCr⟩ := h
  let G := C.gates.length
  let ρ : ℕ → ℕ := fun i => if i < n then i else if i < n' then n + m + G + i
    else if i < n' + m then n + (i - n') else if i < n' + m' then n + m + G + i
    else n + m + (i - (n' + m'))
  refine ⟨⟨C.gates.map (relabel ρ), ρ C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact ⟨(hCm g' hg').1, by simpa [relabel] using (hCm g' hg').2⟩
  · simpa [Circuit.size] using hCs
  · intro u v
    have hu := u.2
    have hv := v.2
    have hx : (oneEach (Fin.castLE hn u) (Fin.castLE hm v)).length = n' + m' := by simp [oneEach]
    have hw : (oneEach u v).length = n + m := by simp [oneEach]
    have key := relabel_spec_gen (oneEach (Fin.castLE hn u) (Fin.castLE hm v)) (oneEach u v) ρ G
      (fun i hi => by
        rw [hx] at hi
        rw [hw, hx]
        have h1 : ¬ i < n := by omega
        have h2 : ¬ i < n' := by omega
        have h3 : ¬ i < n' + m := by omega
        have h4 : ¬ i < n' + m' := by omega
        simp only [ρ, h1, h2, h3, h4, ↓reduceIte])
      (fun i hi => by
        rw [hx] at hi
        rw [hw, oneEach_getD, oneEach_getD]
        simp only [Fin.val_castLE]
        by_cases h1 : i < n
        · left
          simp only [ρ, h1, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          rw [decide_eq_decide]
          omega
        · by_cases h2 : i < n'
          · right
            simp only [ρ, h1, h2, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            rw [decide_eq_false_iff_not]
            omega
          · by_cases h3 : i < n' + m
            · left
              simp only [ρ, h1, h2, h3, ↓reduceIte]
              refine ⟨by omega, ?_⟩
              rw [decide_eq_decide]
              omega
            · right
              have h4 : i < n' + m' := hi
              simp only [ρ, h1, h2, h3, h4, ↓reduceIte]
              refine ⟨by omega, ?_⟩
              rw [decide_eq_false_iff_not]
              omega)
      C.gates (le_refl _) C.output
    show (wiresFrom (C.gates.map (relabel ρ)) (oneEach u v)).getD (ρ C.output) false = A u v
    rw [key, ← hAB u v, ← hCr]
    rfl

/-- The graph `A` on `N` vertices a side, padded with isolated vertices to `M` a side. -/
def pad {N : ℕ} (A : Fin N → Fin N → Bool) (M : ℕ) : Fin M → Fin M → Bool :=
  fun u v => if h : (u : ℕ) < N ∧ (v : ℕ) < N then A ⟨u, h.1⟩ ⟨v, h.2⟩ else false

/-- Padding with isolated vertices keeps every representation lower bound. -/
theorem pad_lower {N M r : ℕ} (A : Fin N → Fin N → Bool) (hNM : N ≤ M)
    (h : ¬ RepSizeAtMost A r) : ¬ RepSizeAtMost (pad A M) r := by
  intro h'
  apply h
  refine rep_restrict A (pad A M) hNM hNM (fun u v => ?_) h'
  have hu := u.2
  have hv := v.2
  simp [pad, hu, hv]

theorem succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

theorem add_two_le_two_pow (b : ℕ) (hb : 2 ≤ b) : b + 2 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ]; omega

/-- From `k = 3` on, each literal block costs at least `2 * 2 ^ k` gates. -/
theorem two_pow_le_sideCost (k : ℕ) (hk : 3 ≤ k) : 2 * 2 ^ k ≤ sideCost k := by
  have h1 := succ_le_two_pow (k / 2)
  have h2 := add_two_le_two_pow (k - k / 2) (by omega)
  unfold sideCost
  omega

/-- Why the bridge cannot turn a lower bound of `2 N` gates into a circuit lower bound: for every
graph padded from `N` to `2 ^ k` vertices a side (`N ≤ 2 ^ k`, `k ≥ 3`), the literal blocks alone
already cost more than `2 N`, so the hypothesis `2 s + sideCost k + sideCost k ≤ 2 N` of
`circuit_lower_of_rep_lower` has no solution `s`. The projective-plane bound of `2 N + 1` gates
(`PlaneLower`) sits in the window below `4 N` where the bridge says nothing. -/
theorem bridge_needs_more_than_2N (k N s : ℕ) (hk : 3 ≤ k) (hN : N ≤ 2 ^ k) :
    ¬ 2 * s + sideCost k + sideCost k ≤ 2 * N := by
  have := two_pow_le_sideCost k hk
  have := Nat.two_pow_pos k
  omega

end PEqualNP.MetaComplexity.BridgeSharp
