import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73441

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [16, 2]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [20, 0]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [22, 15]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73441

theorem PEqualNP.Outside.L_meta_73441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690026 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73441.C0, PEqualNP.Outside.L_meta_73441.m0,
    PEqualNP.Outside.L_meta_73441.r0, by decide, ?_⟩
  decide +kernel
