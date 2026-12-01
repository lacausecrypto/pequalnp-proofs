import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73381

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73381

theorem PEqualNP.Outside.L_meta_73381 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624555 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73381.C0, PEqualNP.Outside.L_meta_73381.m0,
    PEqualNP.Outside.L_meta_73381.r0, by decide, ?_⟩
  decide +kernel
