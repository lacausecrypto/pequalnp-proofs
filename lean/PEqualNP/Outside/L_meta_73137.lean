import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73137

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73137

theorem PEqualNP.Outside.L_meta_73137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73137.C0, PEqualNP.Outside.L_meta_73137.m0,
    PEqualNP.Outside.L_meta_73137.r0, by decide, ?_⟩
  decide +kernel
