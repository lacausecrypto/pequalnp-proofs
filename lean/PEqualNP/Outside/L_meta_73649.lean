import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73649

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [19, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [21, 20]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [23, 18]⟩, ⟨GateOp.or, [24, 22]⟩, ⟨GateOp.not, [25]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73649

theorem PEqualNP.Outside.L_meta_73649 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25841133 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73649.C0, PEqualNP.Outside.L_meta_73649.m0,
    PEqualNP.Outside.L_meta_73649.r0, by decide, ?_⟩
  decide +kernel
