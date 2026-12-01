import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73593

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [13, 3]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73593

theorem PEqualNP.Outside.L_meta_73593 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755687 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73593.C0, PEqualNP.Outside.L_meta_73593.m0,
    PEqualNP.Outside.L_meta_73593.r0, by decide, ?_⟩
  decide +kernel
