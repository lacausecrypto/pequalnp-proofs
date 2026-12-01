import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73247

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 12]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73247

theorem PEqualNP.Outside.L_meta_73247 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621415 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73247.C0, PEqualNP.Outside.L_meta_73247.m0,
    PEqualNP.Outside.L_meta_73247.r0, by decide, ?_⟩
  decide +kernel
