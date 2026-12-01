import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73665

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [21, 6]⟩, ⟨GateOp.and, [20, 22]⟩, ⟨GateOp.or, [23, 14]⟩, ⟨GateOp.or, [24, 19]⟩, ⟨GateOp.not, [25]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73665

theorem PEqualNP.Outside.L_meta_73665 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873902 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73665.C0, PEqualNP.Outside.L_meta_73665.m0,
    PEqualNP.Outside.L_meta_73665.r0, by decide, ?_⟩
  decide +kernel
