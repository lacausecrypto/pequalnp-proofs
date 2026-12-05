import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899916398874066943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
