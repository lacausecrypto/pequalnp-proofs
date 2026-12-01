import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73637

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [14, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73637

theorem PEqualNP.Outside.L_meta_73637 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 7 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24886759 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73637.C0, PEqualNP.Outside.L_meta_73637.m0,
    PEqualNP.Outside.L_meta_73637.r0, by decide, ?_⟩
  decide +kernel
