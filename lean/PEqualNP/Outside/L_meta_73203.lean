import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73203

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [19, 12]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [22, 15]⟩, ⟨GateOp.or, [23, 16]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73203

theorem PEqualNP.Outside.L_meta_73203 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620328 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73203.C0, PEqualNP.Outside.L_meta_73203.m0,
    PEqualNP.Outside.L_meta_73203.r0, by decide, ?_⟩
  decide +kernel
