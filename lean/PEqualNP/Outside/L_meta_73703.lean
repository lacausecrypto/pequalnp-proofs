import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73703

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [19, 7]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73703

theorem PEqualNP.Outside.L_meta_73703 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 19 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935275 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73703.C0, PEqualNP.Outside.L_meta_73703.m0,
    PEqualNP.Outside.L_meta_73703.r0, by decide, ?_⟩
  decide +kernel
