import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158761 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388849893965568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
