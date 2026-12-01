import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73545

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73545

theorem PEqualNP.Outside.L_meta_73545 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755563 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73545.C0, PEqualNP.Outside.L_meta_73545.m0,
    PEqualNP.Outside.L_meta_73545.r0, by decide, ?_⟩
  decide +kernel
