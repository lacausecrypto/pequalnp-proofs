import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73385

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.and, [17, 4]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [19, 10]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73385

theorem PEqualNP.Outside.L_meta_73385 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624611 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73385.C0, PEqualNP.Outside.L_meta_73385.m0,
    PEqualNP.Outside.L_meta_73385.r0, by decide, ?_⟩
  decide +kernel
