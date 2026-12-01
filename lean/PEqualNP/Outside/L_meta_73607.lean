import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73607

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73607

theorem PEqualNP.Outside.L_meta_73607 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24759791 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73607.C0, PEqualNP.Outside.L_meta_73607.m0,
    PEqualNP.Outside.L_meta_73607.r0, by decide, ?_⟩
  decide +kernel
