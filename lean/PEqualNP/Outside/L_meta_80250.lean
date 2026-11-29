import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80250

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [20, 5]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [24, 3]⟩,
    ⟨GateOp.or, [25, 4]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [26, 27]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [29, 4]⟩,
    ⟨GateOp.and, [30, 7]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [32, 23]⟩,
    ⟨GateOp.or, [33, 28]⟩,
    ⟨GateOp.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_80250

open PEqualNP.Outside.L_meta_80250 in
theorem PEqualNP.Outside.L_meta_80250 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42727849367 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
