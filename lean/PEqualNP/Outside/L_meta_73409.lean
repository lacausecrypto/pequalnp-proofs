import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73409

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.or, [18, 6]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [20, 14]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73409

theorem PEqualNP.Outside.L_meta_73409 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 12 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690017 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73409.C0, PEqualNP.Outside.L_meta_73409.m0,
    PEqualNP.Outside.L_meta_73409.r0, by decide, ?_⟩
  decide +kernel
