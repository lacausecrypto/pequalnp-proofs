import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73313

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73313

theorem PEqualNP.Outside.L_meta_73313 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624419 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73313.C0, PEqualNP.Outside.L_meta_73313.m0,
    PEqualNP.Outside.L_meta_73313.r0, by decide, ?_⟩
  decide +kernel
