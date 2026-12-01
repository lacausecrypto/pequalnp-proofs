import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73549

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 12]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73549

theorem PEqualNP.Outside.L_meta_73549 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755619 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73549.C0, PEqualNP.Outside.L_meta_73549.m0,
    PEqualNP.Outside.L_meta_73549.r0, by decide, ?_⟩
  decide +kernel
