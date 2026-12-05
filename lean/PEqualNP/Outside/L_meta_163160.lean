import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (936480493212205056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
