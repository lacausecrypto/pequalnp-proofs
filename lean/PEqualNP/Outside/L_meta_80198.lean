import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80198

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.or, [21, 5]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [23, 7]⟩,
    ⟨GateOp.or, [26, 10]⟩,
    ⟨GateOp.and, [25, 27]⟩,
    ⟨GateOp.or, [27, 9]⟩,
    ⟨GateOp.and, [5, 29]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [31, 24]⟩,
    ⟨GateOp.or, [32, 28]⟩,
    ⟨GateOp.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_80198

open PEqualNP.Outside.L_meta_80198 in
theorem PEqualNP.Outside.L_meta_80198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63436389857 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
