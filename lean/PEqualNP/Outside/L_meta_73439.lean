import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73439

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [18, 9]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73439

theorem PEqualNP.Outside.L_meta_73439 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690025 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73439.C0, PEqualNP.Outside.L_meta_73439.m0,
    PEqualNP.Outside.L_meta_73439.r0, by decide, ?_⟩
  decide +kernel
