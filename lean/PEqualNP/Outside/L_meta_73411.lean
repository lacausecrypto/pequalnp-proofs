import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73411

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [18, 8]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73411

theorem PEqualNP.Outside.L_meta_73411 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690019 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73411.C0, PEqualNP.Outside.L_meta_73411.m0,
    PEqualNP.Outside.L_meta_73411.r0, by decide, ?_⟩
  decide +kernel
