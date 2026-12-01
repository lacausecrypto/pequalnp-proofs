import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73807

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73807

theorem PEqualNP.Outside.L_meta_73807 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922575 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73807.C0, PEqualNP.Outside.L_meta_73807.m0,
    PEqualNP.Outside.L_meta_73807.r0, by decide, ?_⟩
  decide +kernel
