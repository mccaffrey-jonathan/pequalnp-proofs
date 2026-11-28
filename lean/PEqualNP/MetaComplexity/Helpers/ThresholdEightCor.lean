import PEqualNP.MetaComplexity.Helpers.ThresholdEight
import PEqualNP.MetaComplexity.Helpers.CrownComposed
import PEqualNP.Outside.L_meta_18153
import PEqualNP.Outside.L_meta_18183

/-!
# Consequences of `circuitEightLower` (monotone "at least 2 of 8" needs 19 gates)

These are the consequences claimed in our search-only post
https://github.com/open-goat/pequalnp-proofs/discussions/38185#discussioncomment-19952592 (M(8) = 19 by search),
now with Lean proofs. The 10-input case (M(10) is 23 or 24) is not covered here.

* `crown_lower_3n3`: crown_n ≥ 3n + 3 for n ≥ 8, with the induction of `CrownComposed.crown_lower_3n2`, base
  `crown8_ge27` and step L-meta-18153.
* `m8_eq`: M(8) = 19. The upper side is `crown8_upper` (L-meta-18183 at 2 x 4) through `crown_iff_th2`.
* `m9_lower`, `m9_eq`: M(9) = 21. The lower side is crown_9 ≥ 30 through `crown_iff_th2`; the upper side is
  L-meta-18183 at 3 x 3.
* `repSize_crown9`: crown_9 = 30.

Here M(n) is the least size of a `Monotone2` circuit that computes "at least 2 of n" on every input.
-/

namespace PNPFork.ThresholdEightCor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- crown_n ≥ 3n + 3 for n ≥ 8: the induction of `crown_lower_3n2`, with base `crown8_ge27`. -/
theorem crown_lower_3n3 : (∀ n s : ℕ, 8 ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + 3 ≤ s) := by
  intro n s hn
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    intro h
    have h27 := PNPFork.ThresholdEight.crown8_ge27 s h
    omega
  | succ m hm ih =>
    intro h
    obtain ⟨C, hC, hs, hr⟩ := h
    have h3 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m + 1) => decide (u ≠ v))
        ((max s 3 - 3) + 3) := ⟨C, hC, by omega, hr⟩
    have hm' := ih _ (PEqualNP.Outside.L_meta_18153 m _ h3)
    omega

/-- M(8) = 19: some monotone circuit with 19 gates computes "at least 2 of 8", and none with fewer. -/
theorem m8_eq :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ 19 ∧
      ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) ∧
    (∀ C : Circuit, Monotone2 C →
      (∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) → 19 ≤ C.size) :=
  ⟨(PEqualNP.MetaComplexity.CrownComposed.crown_iff_th2 8 19 (by norm_num)).1
      PNPFork.ThresholdEight.crown8_upper,
   fun C ok spec => PNPFork.ThresholdEight.circuitEightLower C ok spec⟩

/-- M(9) ≥ 21: a monotone circuit with t gates for "at least 2 of 9" gives a crown_9 representation with
9 + t gates, and crown_9 ≥ 30. -/
theorem m9_lower (C : Circuit) (ok : Monotone2 C)
    (spec : ∀ x : Fin 9 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) :
    21 ≤ C.size := by
  have h := (PEqualNP.MetaComplexity.CrownComposed.crown_iff_th2 9 C.size (by norm_num)).2 ⟨C, ok, le_refl _, spec⟩
  have := crown_lower_3n3 9 (9 + C.size) (by norm_num) h
  omega

/-- crown_9 ≤ 30: L-meta-18183 at r = 3, c = 3 (3·9 + 2·6 − 9 = 30). -/
theorem crown9_upper : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 9 => decide (u ≠ v)) 30 :=
  PEqualNP.Outside.L_meta_18183 3 3 (by norm_num) (by norm_num)

/-- M(9) = 21. -/
theorem m9_eq :
    (∃ C : Circuit, Monotone2 C ∧ C.size ≤ 21 ∧
      ∀ x : Fin 9 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) ∧
    (∀ C : Circuit, Monotone2 C →
      (∀ x : Fin 9 → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) → 21 ≤ C.size) :=
  ⟨(PEqualNP.MetaComplexity.CrownComposed.crown_iff_th2 9 21 (by norm_num)).1 crown9_upper, m9_lower⟩

theorem repSize_crown9 : PEqualNP.Represents.repSize (fun u v : Fin 9 => decide (u ≠ v)) = 30 := by
  unfold PEqualNP.Represents.repSize
  apply le_antisymm
  · exact sInf_le ⟨30, by norm_num, crown9_upper⟩
  · apply le_sInf
    rintro b ⟨k, rfl, hk⟩
    exact_mod_cast crown_lower_3n3 9 k (by norm_num) hk

end PNPFork.ThresholdEightCor

#print axioms PNPFork.ThresholdEightCor.crown_lower_3n3
#print axioms PNPFork.ThresholdEightCor.m8_eq
#print axioms PNPFork.ThresholdEightCor.m9_lower
#print axioms PNPFork.ThresholdEightCor.m9_eq
#print axioms PNPFork.ThresholdEightCor.crown9_upper
#print axioms PNPFork.ThresholdEightCor.repSize_crown9
