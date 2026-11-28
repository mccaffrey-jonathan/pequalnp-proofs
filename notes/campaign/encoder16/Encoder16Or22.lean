import Mathlib
import PEqualNP.Defs

/-! A 22-gate OR-only circuit for the binary encoder on 16 one-hot inputs (the form of desk unit
L-meta-19061, with OR gates only). Found by an exact SAT search on the 11 inputs with at least two
bits set (18 gates), plus one OR gate per bit for the inputs 1, 2, 4, 8. Together with
`PNPFork.OrOnly22.or_only_encoder16_ge22` (OrOnly22.lean), 22 is the least size with OR gates only. -/

namespace PNPFork.OrOnly22

theorem or_only_encoder16_le22 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧ C.size ≤ 22 ∧
      ∀ v : Fin 4, ∃ w : ℕ, ∀ p : Fin 16,
        (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = Nat.testBit p.val v.val := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 19]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 26]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 25]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 28]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 31]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 30]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [33, 8]⟩], 0⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro v
    refine ⟨(![34, 35, 36, 37] : Fin 4 → ℕ) v, ?_⟩
    revert v
    decide +kernel

end PNPFork.OrOnly22

#print axioms PNPFork.OrOnly22.or_only_encoder16_le22
