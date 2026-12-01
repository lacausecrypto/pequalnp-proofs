import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73609

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [13, 3]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73609

theorem PEqualNP.Outside.L_meta_73609 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24792559 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73609.C0, PEqualNP.Outside.L_meta_73609.m0,
    PEqualNP.Outside.L_meta_73609.r0, by decide, ?_⟩
  decide +kernel
