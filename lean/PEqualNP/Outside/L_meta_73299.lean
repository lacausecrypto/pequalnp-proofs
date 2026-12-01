import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73299

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [17, 5]⟩], 18⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73299

theorem PEqualNP.Outside.L_meta_73299 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 9 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624227 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73299.C0, PEqualNP.Outside.L_meta_73299.m0,
    PEqualNP.Outside.L_meta_73299.r0, by decide, ?_⟩
  decide +kernel
