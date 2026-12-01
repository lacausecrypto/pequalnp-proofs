import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73535

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [20, 5]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73535

theorem PEqualNP.Outside.L_meta_73535 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755553 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73535.C0, PEqualNP.Outside.L_meta_73535.m0,
    PEqualNP.Outside.L_meta_73535.r0, by decide, ?_⟩
  decide +kernel
