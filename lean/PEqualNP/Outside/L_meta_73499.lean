import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73499

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73499

theorem PEqualNP.Outside.L_meta_73499 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690153 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73499.C0, PEqualNP.Outside.L_meta_73499.m0,
    PEqualNP.Outside.L_meta_73499.r0, by decide, ?_⟩
  decide +kernel
