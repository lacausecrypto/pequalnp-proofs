import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73579

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [18, 1]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73579

theorem PEqualNP.Outside.L_meta_73579 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755627 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73579.C0, PEqualNP.Outside.L_meta_73579.m0,
    PEqualNP.Outside.L_meta_73579.r0, by decide, ?_⟩
  decide +kernel
