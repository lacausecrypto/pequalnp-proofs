import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73341

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73341

theorem PEqualNP.Outside.L_meta_73341 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624457 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73341.C0, PEqualNP.Outside.L_meta_73341.m0,
    PEqualNP.Outside.L_meta_73341.r0, by decide, ?_⟩
  decide +kernel
