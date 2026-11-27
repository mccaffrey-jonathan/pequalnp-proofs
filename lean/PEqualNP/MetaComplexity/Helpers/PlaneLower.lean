import PEqualNP.MetaComplexity.Helpers.SharedLower

/-!
# Projective planes need `2 N + 1` gates, uniformly in the order

Helper module. `A p l` says point `p` lies on line `l`, points and lines both numbered by `Fin N`.

* `plane_lower`: from the incidence axioms (two points on exactly one line, two lines through
  exactly one point, four points with no three on a line), `¬ RepSizeAtMost A (2 * N)`.
* `plane1629_lower`: the same conclusion under the plane hypotheses of the L-meta-1629
  sub-lemmas (`2 ≤ q`, `N = q ^ 2 + q + 1`, `q + 1` points on every line, two points on a unique
  line). Only those hypotheses are shared: L-meta-1629 asks about circuits that must also reject
  inputs with at most `q` lines on and no incident pair, a promise between the one-a-side
  representation used here and the full monotone function. This theorem says nothing about that
  target.
* `fano_lower`, `fano1629`: the Fano plane (`q = 2`, `N = 7`) satisfies the hypotheses of both.

Prior work. Every point and every line of a plane is forced, so `r = 2 N` and the plane contains
the four-vertex path of `RepPath.path`, which already gives `repSize ≥ 2 N`; discussion open-goat/pequalnp-proofs#33154
reports the same `2 N` floor from L-meta-25472. The new content is the one extra gate, through
`SharedLower.p6_lower`: a plane contains an induced six-vertex path.

Scope. `2 N + 1` holds uniformly in the order of the plane and is one gate over the known `2 N`
for planes. It is below the level the project already has for other explicit families: `3 n + 1`
for the crown (L-meta-18487) and about `5 n / 2` for L-meta-7147, L-meta-8177 and L-meta-17365.
Planes are a different family from those. Only bounds above about `4 N` would become circuit
lower bounds through the bridge (the window `[2 N, 4 N]` is Jukna's Research Problem 1.38), and
`BridgeSharp.bridge_needs_more_than_2N` shows that no bound at the `2 N` level does.
-/

namespace PEqualNP.MetaComplexity.PlaneLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.Represents RepReads SharedLower

/-- **Projective planes need two gates more than the forced-reads count.** `A p l` says point `p`
lies on line `l` (points and lines both numbered by `Fin N`). Two distinct points lie on exactly
one line, two distinct lines meet in exactly one point, and four distinct points have no three on
a line. Then every point and every line is forced, and no circuit of AND and OR gates of fan-in at
most two with `2 N` gates represents the incidence graph: `repSize ≥ 2 N + 1`. -/
theorem plane_lower {N : ℕ} (A : Fin N → Fin N → Bool)
    (hpp : ∀ p p' : Fin N, p ≠ p' → ∃! l : Fin N, A p l = true ∧ A p' l = true)
    (hll : ∀ l l' : Fin N, l ≠ l' → ∃! p : Fin N, A p l = true ∧ A p l' = true)
    (hnd : ∃ e1 e2 e3 e4 : Fin N, e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e3 ≠ e4 ∧
      ∀ l : Fin N, ¬ (A e1 l = true ∧ A e2 l = true ∧ A e3 l = true) ∧
        ¬ (A e1 l = true ∧ A e2 l = true ∧ A e4 l = true) ∧
        ¬ (A e1 l = true ∧ A e3 l = true ∧ A e4 l = true) ∧
        ¬ (A e2 l = true ∧ A e3 l = true ∧ A e4 l = true)) :
    ¬ RepSizeAtMost A (2 * N) := by
  obtain ⟨e1, e2, e3, e4, d12, d13, _, d23, d24, _, hnc⟩ := hnd
  obtain ⟨L12, ⟨h12a, h12b⟩, _⟩ := hpp e1 e2 d12
  obtain ⟨L13, ⟨h13a, h13b⟩, _⟩ := hpp e1 e3 d13
  obtain ⟨L23, ⟨h23a, h23b⟩, _⟩ := hpp e2 e3 d23
  obtain ⟨L24, ⟨h24a, h24b⟩, _⟩ := hpp e2 e4 d24
  -- every line misses one of `e2, e3, e4`
  have off : ∀ l : Fin N, ∃ u, A u l = false := by
    intro l
    by_cases h2 : A e2 l = true
    · by_cases h3 : A e3 l = true
      · by_cases h4 : A e4 l = true
        · exact absurd ⟨h2, h3, h4⟩ (hnc l).2.2.2
        · exact ⟨e4, by simpa using h4⟩
      · exact ⟨e3, by simpa using h3⟩
    · exact ⟨e2, by simpa using h2⟩
  -- every point lies on a line
  have on : ∀ p : Fin N, ∃ l, A p l = true := by
    intro p
    by_cases hp : p = e1
    · exact ⟨L12, hp ▸ h12a⟩
    · obtain ⟨l, ⟨hl, _⟩, _⟩ := hpp p e1 hp
      exact ⟨l, hl⟩
  -- every point misses a line
  have miss : ∀ p : Fin N, ∃ l, A p l = false := by
    intro p
    by_cases a1 : A p L12 = true
    · by_cases a2 : A p L13 = true
      · by_cases a3 : A p L23 = true
        · exfalso
          by_cases hp : p = e1
          · subst hp; exact (hnc L23).1 ⟨a3, h23a, h23b⟩
          · have e := (hpp p e1 hp).unique ⟨a1, h12a⟩ ⟨a2, h13a⟩
            subst e
            exact (hnc L12).1 ⟨h12a, h12b, h13b⟩
        · exact ⟨L23, by simpa using a3⟩
      · exact ⟨L13, by simpa using a2⟩
    · exact ⟨L12, by simpa using a1⟩
  -- every line has a point
  have pt : ∀ l : Fin N, ∃ p, A p l = true := by
    intro l
    have h1224 : L12 ≠ L24 := fun e => (hnc L12).2.1 ⟨h12a, h12b, e ▸ h24b⟩
    by_cases hl : l = L12
    · obtain ⟨p, ⟨hp, _⟩, _⟩ := hll l L24 (hl ▸ h1224)
      exact ⟨p, hp⟩
    · obtain ⟨p, ⟨hp, _⟩, _⟩ := hll l L12 hl
      exact ⟨p, hp⟩
  have hL : forcedL A = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro p _
    obtain ⟨l, hl⟩ := on p
    exact ⟨l, hl, off l⟩
  have hR : forcedR A = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro l _
    obtain ⟨p, hp⟩ := pt l
    exact ⟨p, hp, miss p⟩
  refine p6_lower A (2 * N) e1 e2 e3 L13 L12 L24 h13b h13a h12a h12b h24a ?_ ?_ ?_ ?_
  · cases h : A e3 L12
    · rfl
    · exact absurd ⟨h12a, h12b, h⟩ (hnc L12).1
  · cases h : A e1 L24
    · rfl
    · exact absurd ⟨h, h24a, h24b⟩ (hnc L24).2.1
  · cases h : A e2 L13
    · rfl
    · exact absurd ⟨h13a, h, h13b⟩ (hnc L13).1
  · rw [hL, hR, Finset.card_univ, Fintype.card_fin]; omega

/-- **The same bound under the hypotheses of L-meta-1629.** A plane of order `q ≥ 2` on
`N = q ^ 2 + q + 1` points and lines, every line with `q + 1` points, two distinct points on exactly
one line: the incidence graph has `repSize ≥ 2 N + 1`. -/
theorem plane1629_lower (q N : ℕ) (I : Fin N → Fin N → Prop) [DecidableRel I] (hq : 2 ≤ q)
    (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpp : ∀ p p' : Fin N, p ≠ p' → ∃! l : Fin N, I p l ∧ I p' l) :
    ¬ RepSizeAtMost (fun p l : Fin N => decide (I p l)) (2 * N) := by
  have hq2 : 4 ≤ q ^ 2 := by
    have := Nat.pow_le_pow_left hq 2
    simpa using this
  have hq3 : 2 * q ≤ q ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right q hq
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  -- a point off any line, and off any two lines
  have off1 : ∀ l : Fin N, ∃ p, ¬ I p l := by
    intro l
    by_contra h
    have h' : ∀ p, I p l := fun p => by
      by_contra hp
      exact h ⟨p, hp⟩
    have e : Finset.univ.filter (fun p => I p l) = Finset.univ :=
      Finset.filter_true_of_mem (fun p _ => h' p)
    have := hline l
    rw [e, Finset.card_univ, hcard] at this
    omega
  have off2 : ∀ l l' : Fin N, ∃ p, ¬ I p l ∧ ¬ I p l' := by
    intro l l'
    by_contra h
    have h' : ∀ p, ¬ I p l → I p l' := fun p hp => by
      by_contra hp'
      exact h ⟨p, hp, hp'⟩
    have e : Finset.univ.filter (fun p => I p l) ∪ Finset.univ.filter (fun p => I p l') =
        Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro p
      by_cases hp : I p l
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h' p hp⟩)
    have := Finset.card_union_le (Finset.univ.filter (fun p => I p l))
      (Finset.univ.filter (fun p => I p l'))
    rw [e, Finset.card_univ, hcard, hline l, hline l'] at this
    omega
  -- two points on any line
  have two : ∀ l : Fin N, ∃ p1 p2, p1 ≠ p2 ∧ I p1 l ∧ I p2 l := by
    intro l
    have h1 : 1 < (Finset.univ.filter (fun p => I p l)).card := by rw [hline l]; omega
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.1 h1
    exact ⟨p1, p2, hne, (Finset.mem_filter.1 hp1).2, (Finset.mem_filter.1 hp2).2⟩
  have l0 : Fin N := ⟨0, by omega⟩
  obtain ⟨a, b, hab, hay, hby⟩ := two l0
  obtain ⟨c, hcy⟩ := off1 l0
  have hac : a ≠ c := fun e => hcy (e ▸ hay)
  have hbc : b ≠ c := fun e => hcy (e ▸ hby)
  obtain ⟨x, ⟨hax, hcx⟩, _⟩ := hpp a c hac
  obtain ⟨w, ⟨hbw, hcw⟩, _⟩ := hpp b c hbc
  obtain ⟨f, hfy, hfw⟩ := off2 l0 w
  have hbf : b ≠ f := fun e => hfy (e ▸ hby)
  obtain ⟨z, ⟨hbz, hfz⟩, _⟩ := hpp b f hbf
  have haz : ¬ I a z := by
    intro h
    have e := (hpp a b hab).unique ⟨h, hbz⟩ ⟨hay, hby⟩
    exact hfy (e ▸ hfz)
  have hbx : ¬ I b x := by
    intro h
    have e := (hpp a b hab).unique ⟨hax, h⟩ ⟨hay, hby⟩
    exact hcy (e ▸ hcx)
  -- every point and every line is forced
  have hL : forcedL (fun p l : Fin N => decide (I p l)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro p _
    have : ∃ p', p' ≠ p := by
      by_cases hpa : a = p
      · exact ⟨b, fun e => hab (hpa.trans e.symm)⟩
      · exact ⟨a, hpa⟩
    obtain ⟨p', hp'⟩ := this
    obtain ⟨l, ⟨hpl, _⟩, _⟩ := hpp p p' (Ne.symm hp')
    obtain ⟨u, hu⟩ := off1 l
    exact ⟨l, decide_eq_true hpl, u, decide_eq_false hu⟩
  have hR : forcedR (fun p l : Fin N => decide (I p l)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro l _
    obtain ⟨p1, p2, h12, h1, h2⟩ := two l
    obtain ⟨g, hg⟩ := off1 l
    have hg2 : g ≠ p2 := fun e => hg (e ▸ h2)
    obtain ⟨l', ⟨hgl, hp2l⟩, _⟩ := hpp g p2 hg2
    have hp1 : ¬ I p1 l' := by
      intro h
      have e := (hpp p1 p2 h12).unique ⟨h, hp2l⟩ ⟨h1, h2⟩
      exact hg (e ▸ hgl)
    exact ⟨p1, decide_eq_true h1, l', decide_eq_false hp1⟩
  refine p6_lower _ (2 * N) a b c x l0 z (decide_eq_true hcx) (decide_eq_true hax)
    (decide_eq_true hay) (decide_eq_true hby) (decide_eq_true hbz) (decide_eq_false hcy)
    (decide_eq_false haz) (decide_eq_false hbx) ?_
  rw [hL, hR, Finset.card_univ, Fintype.card_fin]; omega

/-- The Fano plane: lines `{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}`. -/
def fano (p l : Fin 7) : Bool := ([7, 25, 97, 42, 82, 76, 52].getD l.val 0).testBit p.val

/-- Sanity check that the hypotheses of `plane_lower` are satisfiable: the Fano plane needs at
least 15 gates. -/
theorem fano_lower : ¬ RepSizeAtMost fano 14 := by
  have E1 : ∀ p p' : Fin 7, p ≠ p' → ∃ l : Fin 7, fano p l = true ∧ fano p' l = true := by
    decide
  have U1 : ∀ p p' l l' : Fin 7, p ≠ p' → fano p l = true → fano p' l = true →
      fano p l' = true → fano p' l' = true → l' = l := by decide
  have E2 : ∀ l l' : Fin 7, l ≠ l' → ∃ p : Fin 7, fano p l = true ∧ fano p l' = true := by
    decide
  have U2 : ∀ l l' p p' : Fin 7, l ≠ l' → fano p l = true → fano p l' = true →
      fano p' l = true → fano p' l' = true → p' = p := by decide
  refine plane_lower fano (fun p p' h => ?_) (fun l l' h => ?_) ⟨0, 1, 3, 6, by decide⟩
  · obtain ⟨l, hl⟩ := E1 p p' h
    exact ⟨l, hl, fun l' hl' => U1 p p' l l' h hl.1 hl.2 hl'.1 hl'.2⟩
  · obtain ⟨p, hp⟩ := E2 l l' h
    exact ⟨p, hp, fun p' hp' => U2 l l' p p' h hp.1 hp.2 hp'.1 hp'.2⟩

/-- The Fano plane with `q = 2`, `N = 7` satisfies the hypotheses of `plane1629_lower`: it needs
at least 15 gates. -/
theorem fano1629 : ¬ RepSizeAtMost (fun p l : Fin 7 => decide (fano p l = true)) (2 * 7) := by
  have E1 : ∀ p p' : Fin 7, p ≠ p' → ∃ l : Fin 7, fano p l = true ∧ fano p' l = true := by
    decide
  have U1 : ∀ p p' l l' : Fin 7, p ≠ p' → fano p l = true → fano p' l = true →
      fano p l' = true → fano p' l' = true → l' = l := by decide
  refine plane1629_lower 2 7 (fun p l => fano p l = true) le_rfl rfl (by decide) (fun p p' h => ?_)
  obtain ⟨l, hl⟩ := E1 p p' h
  exact ⟨l, hl, fun l' hl' => U1 p p' l l' h hl.1 hl.2 hl'.1 hl'.2⟩

end PEqualNP.MetaComplexity.PlaneLower
