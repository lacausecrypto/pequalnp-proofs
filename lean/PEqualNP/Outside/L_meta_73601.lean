import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73601

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73601

theorem PEqualNP.Outside.L_meta_73601 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755693 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73601.C0, PEqualNP.Outside.L_meta_73601.m0,
    PEqualNP.Outside.L_meta_73601.r0, by decide, ?_⟩
  decide +kernel
