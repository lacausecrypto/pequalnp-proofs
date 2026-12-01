import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73245

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [20, 3]⟩, ⟨GateOp.and, [19, 21]⟩, ⟨GateOp.or, [18, 22]⟩, ⟨GateOp.or, [23, 14]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73245

theorem PEqualNP.Outside.L_meta_73245 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621413 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73245.C0, PEqualNP.Outside.L_meta_73245.m0,
    PEqualNP.Outside.L_meta_73245.r0, by decide, ?_⟩
  decide +kernel
