import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73669

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [21, 15]⟩, ⟨GateOp.or, [22, 18]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73669

theorem PEqualNP.Outside.L_meta_73669 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873967 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73669.C0, PEqualNP.Outside.L_meta_73669.m0,
    PEqualNP.Outside.L_meta_73669.r0, by decide, ?_⟩
  decide +kernel
