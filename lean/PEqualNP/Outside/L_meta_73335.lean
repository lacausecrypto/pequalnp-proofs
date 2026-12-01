import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73335

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [18, 9]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73335

theorem PEqualNP.Outside.L_meta_73335 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624422 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73335.C0, PEqualNP.Outside.L_meta_73335.m0,
    PEqualNP.Outside.L_meta_73335.r0, by decide, ?_⟩
  decide +kernel
