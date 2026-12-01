import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73405

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [19, 12]⟩, ⟨GateOp.or, [21, 15]⟩, ⟨GateOp.or, [22, 20]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73405

theorem PEqualNP.Outside.L_meta_73405 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689987 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73405.C0, PEqualNP.Outside.L_meta_73405.m0,
    PEqualNP.Outside.L_meta_73405.r0, by decide, ?_⟩
  decide +kernel
