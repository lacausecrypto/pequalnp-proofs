import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322229256093440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
