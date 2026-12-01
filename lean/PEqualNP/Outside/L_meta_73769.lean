import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73769

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73769

theorem PEqualNP.Outside.L_meta_73769 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976303 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73769.C0, PEqualNP.Outside.L_meta_73769.m0,
    PEqualNP.Outside.L_meta_73769.r0, by decide, ?_⟩
  decide +kernel
