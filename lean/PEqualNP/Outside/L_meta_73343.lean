import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73343

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [19, 12]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73343

theorem PEqualNP.Outside.L_meta_73343 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624481 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73343.C0, PEqualNP.Outside.L_meta_73343.m0,
    PEqualNP.Outside.L_meta_73343.r0, by decide, ?_⟩
  decide +kernel
