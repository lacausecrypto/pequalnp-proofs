import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73513

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73513

theorem PEqualNP.Outside.L_meta_73513 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724975 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73513.C0, PEqualNP.Outside.L_meta_73513.m0,
    PEqualNP.Outside.L_meta_73513.r0, by decide, ?_⟩
  decide +kernel
