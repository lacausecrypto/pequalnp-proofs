import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73659

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [23, 22]⟩, ⟨GateOp.or, [24, 16]⟩, ⟨GateOp.or, [25, 19]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73659

theorem PEqualNP.Outside.L_meta_73659 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873867 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73659.C0, PEqualNP.Outside.L_meta_73659.m0,
    PEqualNP.Outside.L_meta_73659.r0, by decide, ?_⟩
  decide +kernel
