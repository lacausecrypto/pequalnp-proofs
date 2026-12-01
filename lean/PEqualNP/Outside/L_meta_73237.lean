import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73237

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.and, [18, 0]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 14]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73237

theorem PEqualNP.Outside.L_meta_73237 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620392 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73237.C0, PEqualNP.Outside.L_meta_73237.m0,
    PEqualNP.Outside.L_meta_73237.r0, by decide, ?_⟩
  decide +kernel
