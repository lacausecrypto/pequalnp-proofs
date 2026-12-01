import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73437

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [19, 6]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73437

theorem PEqualNP.Outside.L_meta_73437 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690023 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73437.C0, PEqualNP.Outside.L_meta_73437.m0,
    PEqualNP.Outside.L_meta_73437.r0, by decide, ?_⟩
  decide +kernel
