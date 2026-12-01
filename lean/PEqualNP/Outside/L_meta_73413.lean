import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73413

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [14, 9]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [16, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73413

theorem PEqualNP.Outside.L_meta_73413 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690021 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73413.C0, PEqualNP.Outside.L_meta_73413.m0,
    PEqualNP.Outside.L_meta_73413.r0, by decide, ?_⟩
  decide +kernel
