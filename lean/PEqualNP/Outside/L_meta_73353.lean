import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73353

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [14, 9]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [18, 4]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73353

theorem PEqualNP.Outside.L_meta_73353 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624488 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73353.C0, PEqualNP.Outside.L_meta_73353.m0,
    PEqualNP.Outside.L_meta_73353.r0, by decide, ?_⟩
  decide +kernel
