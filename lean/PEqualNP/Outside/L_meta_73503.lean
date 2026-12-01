import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73503

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [9, 19]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73503

theorem PEqualNP.Outside.L_meta_73503 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690158 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73503.C0, PEqualNP.Outside.L_meta_73503.m0,
    PEqualNP.Outside.L_meta_73503.r0, by decide, ?_⟩
  decide +kernel
