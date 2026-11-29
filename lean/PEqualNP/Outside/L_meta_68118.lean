import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68118

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [20, 0]⟩,
    ⟨GateOp.or, [24, 3]⟩,
    ⟨GateOp.or, [25, 5]⟩,
    ⟨GateOp.and, [26, 10]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [28, 19]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_68118

open PEqualNP.Outside.L_meta_68118 in
theorem PEqualNP.Outside.L_meta_68118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17695885977 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
