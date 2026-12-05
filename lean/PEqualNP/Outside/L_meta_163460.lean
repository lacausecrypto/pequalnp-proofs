import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069465912319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
