import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73507

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73507

theorem PEqualNP.Outside.L_meta_73507 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24692203 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73507.C0, PEqualNP.Outside.L_meta_73507.m0,
    PEqualNP.Outside.L_meta_73507.r0, by decide, ?_⟩
  decide +kernel
