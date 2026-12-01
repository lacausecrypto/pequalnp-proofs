import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73661

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.or, [23, 14]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73661

theorem PEqualNP.Outside.L_meta_73661 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873897 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73661.C0, PEqualNP.Outside.L_meta_73661.m0,
    PEqualNP.Outside.L_meta_73661.r0, by decide, ?_⟩
  decide +kernel
