import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73583

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73583

theorem PEqualNP.Outside.L_meta_73583 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755629 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73583.C0, PEqualNP.Outside.L_meta_73583.m0,
    PEqualNP.Outside.L_meta_73583.r0, by decide, ?_⟩
  decide +kernel
