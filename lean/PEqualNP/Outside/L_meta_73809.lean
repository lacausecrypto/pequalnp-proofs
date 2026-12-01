import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73809

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73809

theorem PEqualNP.Outside.L_meta_73809 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922607 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73809.C0, PEqualNP.Outside.L_meta_73809.m0,
    PEqualNP.Outside.L_meta_73809.r0, by decide, ?_⟩
  decide +kernel
