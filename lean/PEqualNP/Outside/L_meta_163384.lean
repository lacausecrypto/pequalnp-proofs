import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686901968209920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 6]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
