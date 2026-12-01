import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73445

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 15]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73445

theorem PEqualNP.Outside.L_meta_73445 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690091 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73445.C0, PEqualNP.Outside.L_meta_73445.m0,
    PEqualNP.Outside.L_meta_73445.r0, by decide, ?_⟩
  decide +kernel
