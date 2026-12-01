import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73599

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73599

theorem PEqualNP.Outside.L_meta_73599 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755692 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73599.C0, PEqualNP.Outside.L_meta_73599.m0,
    PEqualNP.Outside.L_meta_73599.r0, by decide, ?_⟩
  decide +kernel
