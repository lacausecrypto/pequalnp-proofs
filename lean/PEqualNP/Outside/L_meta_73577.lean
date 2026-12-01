import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73577

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 14]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73577

theorem PEqualNP.Outside.L_meta_73577 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 19 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755626 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73577.C0, PEqualNP.Outside.L_meta_73577.m0,
    PEqualNP.Outside.L_meta_73577.r0, by decide, ?_⟩
  decide +kernel
