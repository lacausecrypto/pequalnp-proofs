import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155579314257727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
