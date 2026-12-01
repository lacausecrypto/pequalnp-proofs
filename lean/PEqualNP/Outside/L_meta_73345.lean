import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73345

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [18, 13]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73345

theorem PEqualNP.Outside.L_meta_73345 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624483 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73345.C0, PEqualNP.Outside.L_meta_73345.m0,
    PEqualNP.Outside.L_meta_73345.r0, by decide, ?_⟩
  decide +kernel
