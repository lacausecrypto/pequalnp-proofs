import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446473843212880440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [5]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [13, 17]⟩], 18⟩
    (by decide +kernel)
