import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73253

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [20, 13]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73253

theorem PEqualNP.Outside.L_meta_73253 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621451 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73253.C0, PEqualNP.Outside.L_meta_73253.m0,
    PEqualNP.Outside.L_meta_73253.r0, by decide, ?_⟩
  decide +kernel
