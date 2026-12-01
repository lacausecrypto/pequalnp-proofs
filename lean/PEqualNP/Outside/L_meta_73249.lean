import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73249

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.and, [16, 2]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 19]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73249

theorem PEqualNP.Outside.L_meta_73249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621417 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73249.C0, PEqualNP.Outside.L_meta_73249.m0,
    PEqualNP.Outside.L_meta_73249.r0, by decide, ?_⟩
  decide +kernel
