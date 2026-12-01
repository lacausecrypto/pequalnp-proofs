import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73159

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73159

theorem PEqualNP.Outside.L_meta_73159 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73159.C0, PEqualNP.Outside.L_meta_73159.m0,
    PEqualNP.Outside.L_meta_73159.r0, by decide, ?_⟩
  decide +kernel
