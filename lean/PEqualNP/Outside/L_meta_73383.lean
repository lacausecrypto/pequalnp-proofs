import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73383

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [18, 14]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73383

theorem PEqualNP.Outside.L_meta_73383 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624609 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73383.C0, PEqualNP.Outside.L_meta_73383.m0,
    PEqualNP.Outside.L_meta_73383.r0, by decide, ?_⟩
  decide +kernel
