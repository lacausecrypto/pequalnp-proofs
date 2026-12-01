import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73399

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [19, 5]⟩, ⟨GateOp.or, [20, 17]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73399

theorem PEqualNP.Outside.L_meta_73399 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 12 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689955 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73399.C0, PEqualNP.Outside.L_meta_73399.m0,
    PEqualNP.Outside.L_meta_73399.r0, by decide, ?_⟩
  decide +kernel
