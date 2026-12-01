import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73281

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 15]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73281

theorem PEqualNP.Outside.L_meta_73281 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 19 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622438 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73281.C0, PEqualNP.Outside.L_meta_73281.m0,
    PEqualNP.Outside.L_meta_73281.r0, by decide, ?_⟩
  decide +kernel
