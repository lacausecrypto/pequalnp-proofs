import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407336975665463155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
