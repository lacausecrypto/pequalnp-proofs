import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73509

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73509

theorem PEqualNP.Outside.L_meta_73509 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24692207 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73509.C0, PEqualNP.Outside.L_meta_73509.m0,
    PEqualNP.Outside.L_meta_73509.r0, by decide, ?_⟩
  decide +kernel
