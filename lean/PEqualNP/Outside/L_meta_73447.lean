import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73447

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [18, 3]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73447

theorem PEqualNP.Outside.L_meta_73447 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690119 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73447.C0, PEqualNP.Outside.L_meta_73447.m0,
    PEqualNP.Outside.L_meta_73447.r0, by decide, ?_⟩
  decide +kernel
