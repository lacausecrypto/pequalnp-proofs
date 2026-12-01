import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73139

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 15]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73139

theorem PEqualNP.Outside.L_meta_73139 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619299 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73139.C0, PEqualNP.Outside.L_meta_73139.m0,
    PEqualNP.Outside.L_meta_73139.r0, by decide, ?_⟩
  decide +kernel
