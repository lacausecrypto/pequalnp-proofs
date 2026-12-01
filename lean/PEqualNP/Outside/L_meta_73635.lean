import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73635

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73635

theorem PEqualNP.Outside.L_meta_73635 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24886755 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73635.C0, PEqualNP.Outside.L_meta_73635.m0,
    PEqualNP.Outside.L_meta_73635.r0, by decide, ?_⟩
  decide +kernel
