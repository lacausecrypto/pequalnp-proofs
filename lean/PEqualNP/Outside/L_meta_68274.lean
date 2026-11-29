import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68274

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.or, [21, 0]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [24, 25]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_68274

open PEqualNP.Outside.L_meta_68274 in
theorem PEqualNP.Outside.L_meta_68274 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34746899184 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
