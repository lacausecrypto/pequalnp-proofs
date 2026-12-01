import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73655

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73655

theorem PEqualNP.Outside.L_meta_73655 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25841263 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73655.C0, PEqualNP.Outside.L_meta_73655.m0,
    PEqualNP.Outside.L_meta_73655.r0, by decide, ?_⟩
  decide +kernel
