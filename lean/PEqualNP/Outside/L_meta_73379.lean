import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73379

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [14, 1]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73379

theorem PEqualNP.Outside.L_meta_73379 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624523 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73379.C0, PEqualNP.Outside.L_meta_73379.m0,
    PEqualNP.Outside.L_meta_73379.r0, by decide, ?_⟩
  decide +kernel
