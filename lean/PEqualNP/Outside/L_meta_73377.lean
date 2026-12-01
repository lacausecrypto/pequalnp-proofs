import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73377

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73377

theorem PEqualNP.Outside.L_meta_73377 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624491 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73377.C0, PEqualNP.Outside.L_meta_73377.m0,
    PEqualNP.Outside.L_meta_73377.r0, by decide, ?_⟩
  decide +kernel
