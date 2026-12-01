import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73311

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73311

theorem PEqualNP.Outside.L_meta_73311 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624417 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73311.C0, PEqualNP.Outside.L_meta_73311.m0,
    PEqualNP.Outside.L_meta_73311.r0, by decide, ?_⟩
  decide +kernel
