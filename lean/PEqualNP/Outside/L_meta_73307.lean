import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73307

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [18, 16]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73307

theorem PEqualNP.Outside.L_meta_73307 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624355 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73307.C0, PEqualNP.Outside.L_meta_73307.m0,
    PEqualNP.Outside.L_meta_73307.r0, by decide, ?_⟩
  decide +kernel
