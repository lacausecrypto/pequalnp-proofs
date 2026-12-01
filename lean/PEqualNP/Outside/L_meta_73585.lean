import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73585

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73585

theorem PEqualNP.Outside.L_meta_73585 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 20 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73585.C0, PEqualNP.Outside.L_meta_73585.m0,
    PEqualNP.Outside.L_meta_73585.r0, by decide, ?_⟩
  decide +kernel
