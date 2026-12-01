import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115684

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_115684

theorem PEqualNP.Outside.L_meta_115684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 9 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_115684.C0, PEqualNP.Outside.L_meta_115684.m0,
    PEqualNP.Outside.L_meta_115684.r0, by decide, ?_⟩
  decide +kernel
