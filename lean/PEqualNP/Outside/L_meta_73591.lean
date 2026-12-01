import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73591

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [19, 12]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73591

theorem PEqualNP.Outside.L_meta_73591 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755685 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73591.C0, PEqualNP.Outside.L_meta_73591.m0,
    PEqualNP.Outside.L_meta_73591.r0, by decide, ?_⟩
  decide +kernel
