import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73449

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [22, 15]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73449

theorem PEqualNP.Outside.L_meta_73449 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 19 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690123 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73449.C0, PEqualNP.Outside.L_meta_73449.m0,
    PEqualNP.Outside.L_meta_73449.r0, by decide, ?_⟩
  decide +kernel
