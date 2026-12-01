import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73595

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [16, 4]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [19, 3]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73595

theorem PEqualNP.Outside.L_meta_73595 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755689 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73595.C0, PEqualNP.Outside.L_meta_73595.m0,
    PEqualNP.Outside.L_meta_73595.r0, by decide, ?_⟩
  decide +kernel
