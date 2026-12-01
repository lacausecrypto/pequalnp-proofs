import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73763

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73763

theorem PEqualNP.Outside.L_meta_73763 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25974383 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73763.C0, PEqualNP.Outside.L_meta_73763.m0,
    PEqualNP.Outside.L_meta_73763.r0, by decide, ?_⟩
  decide +kernel
