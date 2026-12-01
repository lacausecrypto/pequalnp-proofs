import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73767

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 15]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73767

theorem PEqualNP.Outside.L_meta_73767 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976299 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73767.C0, PEqualNP.Outside.L_meta_73767.m0,
    PEqualNP.Outside.L_meta_73767.r0, by decide, ?_⟩
  decide +kernel
