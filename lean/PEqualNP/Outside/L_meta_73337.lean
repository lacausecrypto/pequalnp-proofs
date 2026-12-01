import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73337

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.or, [16, 6]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73337

theorem PEqualNP.Outside.L_meta_73337 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624423 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73337.C0, PEqualNP.Outside.L_meta_73337.m0,
    PEqualNP.Outside.L_meta_73337.r0, by decide, ?_⟩
  decide +kernel
