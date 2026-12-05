import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709487360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
