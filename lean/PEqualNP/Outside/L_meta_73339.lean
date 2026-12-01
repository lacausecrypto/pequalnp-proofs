import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73339

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73339

theorem PEqualNP.Outside.L_meta_73339 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624425 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73339.C0, PEqualNP.Outside.L_meta_73339.m0,
    PEqualNP.Outside.L_meta_73339.r0, by decide, ?_⟩
  decide +kernel
