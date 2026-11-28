import PEqualNP.MetaComplexity.Helpers.ThresholdTen
import PEqualNP.Outside.L_meta_18153
import PEqualNP.MetaComplexity.Helpers.CrownComposed

/-!
# crown_n ≥ 3n + 4 for n ≥ 10

The induction of `CrownComposed.crown_lower_3n2` and `ThresholdEightCor.crown_lower_3n3`, with base
`ThresholdTen.crown10_ge34` (crown_10 ≥ 34 = 3·10 + 4) and step merged L-meta-18153
(crown_{n+1} at s + 3 gives crown_n at s).

`m_lower_2n4`: through `crown_iff_th2`, every monotone fan-in-2 circuit for "at least 2 of n" has at least
2n + 4 gates, for every n ≥ 10.
-/

namespace PNPFork.ThresholdTenCor

theorem crown_lower_3n4 : (∀ n s : ℕ, 10 ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + 4 ≤ s) := by
  intro n s hn
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    intro h
    have h34 := PNPFork.ThresholdTen.crown10_ge34 s h
    omega
  | succ m hm ih =>
    intro h
    obtain ⟨C, hC, hs, hr⟩ := h
    have h3 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin (m + 1) => decide (u ≠ v))
        ((max s 3 - 3) + 3) := ⟨C, hC, by omega, hr⟩
    have hm' := ih _ (PEqualNP.Outside.L_meta_18153 m _ h3)
    omega

/-- M(n) ≥ 2n + 4 for n ≥ 10: a monotone circuit with t gates for "at least 2 of n" gives a crown_n
representation with n + t gates (`crown_iff_th2`), and crown_n ≥ 3n + 4. -/
theorem m_lower_2n4 (n : ℕ) (hn : 10 ≤ n) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (ok : PEqualNP.MetaComplexity.Monotone2 C)
    (spec : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = decide (2 ≤ (List.ofFn x).count true)) :
    2 * n + 4 ≤ C.size := by
  have h := (PEqualNP.MetaComplexity.CrownComposed.crown_iff_th2 n C.size (by omega)).2 ⟨C, ok, le_refl _, spec⟩
  have := crown_lower_3n4 n (n + C.size) hn h
  omega

end PNPFork.ThresholdTenCor

#print axioms PNPFork.ThresholdTenCor.crown_lower_3n4
#print axioms PNPFork.ThresholdTenCor.m_lower_2n4
