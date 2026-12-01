import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73391

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73391

theorem PEqualNP.Outside.L_meta_73391 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 12 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624617 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73391.C0, PEqualNP.Outside.L_meta_73391.m0,
    PEqualNP.Outside.L_meta_73391.r0, by decide, ?_⟩
  decide +kernel
