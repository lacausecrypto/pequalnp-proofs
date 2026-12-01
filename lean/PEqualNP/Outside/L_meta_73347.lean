import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73347

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [16, 9]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73347

theorem PEqualNP.Outside.L_meta_73347 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624484 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73347.C0, PEqualNP.Outside.L_meta_73347.m0,
    PEqualNP.Outside.L_meta_73347.r0, by decide, ?_⟩
  decide +kernel
