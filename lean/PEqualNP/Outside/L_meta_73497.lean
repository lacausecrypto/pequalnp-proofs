import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73497

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [17, 8]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73497

theorem PEqualNP.Outside.L_meta_73497 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690151 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73497.C0, PEqualNP.Outside.L_meta_73497.m0,
    PEqualNP.Outside.L_meta_73497.r0, by decide, ?_⟩
  decide +kernel
