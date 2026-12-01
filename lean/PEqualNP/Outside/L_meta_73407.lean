import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73407

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [0, 19]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [21, 12]⟩, ⟨GateOp.or, [22, 14]⟩, ⟨GateOp.or, [23, 20]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73407

theorem PEqualNP.Outside.L_meta_73407 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689991 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73407.C0, PEqualNP.Outside.L_meta_73407.m0,
    PEqualNP.Outside.L_meta_73407.r0, by decide, ?_⟩
  decide +kernel
