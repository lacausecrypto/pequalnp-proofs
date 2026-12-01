import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73451

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [18, 14]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73451

theorem PEqualNP.Outside.L_meta_73451 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690145 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73451.C0, PEqualNP.Outside.L_meta_73451.m0,
    PEqualNP.Outside.L_meta_73451.r0, by decide, ?_⟩
  decide +kernel
